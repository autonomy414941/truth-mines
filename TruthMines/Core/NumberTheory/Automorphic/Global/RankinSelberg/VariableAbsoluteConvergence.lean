/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableTestDomination
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding

/-! # Joint continuity of genuine variable vector tests and quotient invariance -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "Values" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

private theorem variable_norm_sum_rational_inv {m : ℕ} (Φ : (Fin m→Adele K)→ℂ)
    (γ : GeneralLinearGroup (Fin m) K) (g : AdelicGL m K) (t : Idele K) :
    (∑' ξ : {x : Fin m→K // x≠0},
      ‖Φ (rowScaleRight t (rationalGL m K γ*g) (diagVec (Fin m) K ξ.val))‖)=
    ∑' ξ : {x : Fin m→K // x≠0},
      ‖Φ (rowScaleRight t g (diagVec (Fin m) K ξ.val))‖ := by
  apply Complex.ofReal_injective
  simpa only [mirabolicTheta,Complex.ofReal_tsum] using
    mirabolicTheta_rationalGL_left (fun x=>(‖Φ x‖:ℂ)) γ g t

local notation "test" => fun g=>RestrictedTest.eval (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g)

set_option maxHeartbeats 900000 in
/-- The actual rational row sum with its Mellin twist has an integrable
majorant independent of the norm-one quotient point. The fixed
dominating compact tensor permits reuse of the genuine arithmetic
lattice count at both ends of the idelic class slice. -/
theorem CompactCuspRowFamily.exists_mirabolicTheta_abs_majorant
    (η : CFT.Hecke K) {s : ℂ} (hs : 3<s.re) :
    ∃ W : Idele K→ℝ,Integrable W (Idele.classSlice K) ∧ (∀ t,0≤W t) ∧
      ∀ g t,(∑' ξ : {x : Fin (n+1)→K // x≠0},
        ‖test g (rowScaleRight t g.val (diagVec (Fin (n+1)) K ξ.val))*
          (η.zetaTwist (((n+1:ℕ):ℂ)*s) t)‖ₑ)≤ENNReal.ofReal (W t) := by
  obtain ⟨T,hT⟩ := D.exists_dominatingTest μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  have hmem : T.eval∈SchwartzBruhat (Fin (n+1)) K := Submodule.subset_span ⟨T,rfl⟩
  let N := n+1
  obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)*s.re+1)
  let P := N*(M+3)
  let k := N*N*P
  obtain ⟨C,hC,hdom⟩ := hT k
  obtain ⟨C₁,hC₁,hbd₁⟩ := tsum_norm_rowScaleRight_le_one_le hmem
  obtain ⟨C₂,hC₂,hbd₂⟩ := tsum_norm_rowScaleRight_ge_one_le hmem M
  let ε₁ := (N:ℝ)*(s.re-3)
  let ε₂ := (M:ℝ)-(N:ℝ)*s.re
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.succ_pos n
  have he₁ : 0<ε₁ := mul_pos hN (sub_pos.mpr hs)
  have he₂ : 0<ε₂ := by dsimp [ε₂]; linarith
  let W₀ (t : Idele K) : ℝ :=
    C₁*{t : Idele K | Idele.moduleCharacter t≤1}.indicator
        (fun t=>Idele.moduleCharacter t^ε₁) t+
    C₂*{t : Idele K | 1≤Idele.moduleCharacter t}.indicator
        (fun t=>Idele.moduleCharacter t^(-ε₂)) t
  have hW₀ : Integrable W₀ (Idele.classSlice K) :=
    ((integrableOn_idele_le_rpow (K:=K) zero_lt_one he₁).const_mul C₁).add
      ((integrableOn_idele_ge_neg_rpow (K:=K) zero_lt_one he₂).const_mul C₂)
  have hW₁ (t : Idele K) : 0≤C₁*{u : Idele K|Idele.moduleCharacter u≤1}.indicator
      (fun u=>Idele.moduleCharacter u^ε₁) t :=
    mul_nonneg hC₁ (Set.indicator_nonneg (fun _ _=>Real.rpow_nonneg (Idele.moduleCharacter_pos _).le _) t)
  have hW₂ (t : Idele K) : 0≤C₂*{u : Idele K|1≤Idele.moduleCharacter u}.indicator
      (fun u=>Idele.moduleCharacter u^(-ε₂)) t :=
    mul_nonneg hC₂ (Set.indicator_nonneg (fun _ _=>Real.rpow_nonneg (Idele.moduleCharacter_pos _).le _) t)
  refine ⟨fun t=>C*W₀ t,hW₀.const_mul C,fun t=>mul_nonneg hC (add_nonneg (hW₁ t) (hW₂ t)),?_⟩
  intro g t
  let L := H g.val^(k+k)
  have hH : 1≤H g.val := one_le_multiplicativeQuotientHeight _
  have hL : 0<L := pow_pos (zero_lt_one.trans_le hH) _
  let q := Idele.moduleCharacter t
  have hq : 0<q := Idele.moduleCharacter_pos t
  let v (ξ : {x : Fin N→K // x≠0}) := rowScaleRight t g.val (diagVec (Fin N) K ξ.val)
  have htw : ‖η.zetaTwist ((N:ℂ)*s) t‖=q^((N:ℝ)*s.re) := by
    rw [CFT.Hecke.zetaTwist_apply,norm_mul,η.norm_coe_apply,one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hq]
    congr 1; simp
  have hpow (p : ℕ) (hp : p≤P) : quotientGLHeight g.val^p≤L := by
    calc
      _ ≤ (H g.val^(N*N))^p := pow_le_pow_left₀ (quotientGLHeight_pos _).le
        (quotientGLHeight_le_multiplicative _) _
      _ = H g.val^(N*N*p) := (pow_mul _ _ _).symm
      _ ≤ H g.val^k := pow_le_pow_right₀ hH (Nat.mul_le_mul_left _ hp)
      _ ≤ L := pow_le_pow_right₀ hH (Nat.le_add_right _ _)
  have hTsum : Summable (fun ξ : {x : Fin N→K // x≠0}=>‖T.eval (v ξ)‖) ∧
      (∑' ξ : {x : Fin N→K // x≠0},‖T.eval (v ξ)‖)*q^((N:ℝ)*s.re)≤L*W₀ t := by
    rcases le_total q 1 with hle|hge
    · have hsum := (hbd₁ g.val t hle).1
      have hbound : (∑' ξ : {x : Fin N→K // x≠0},‖T.eval (v ξ)‖)≤
          (C₁*(q^(3*N))⁻¹)*quotientGLHeight g.val^(3*N) := by
        apply le_const_mul_quotientGLHeight_pow_of_rationalGL_le
          (mul_nonneg hC₁ (inv_nonneg.mpr (pow_nonneg hq.le _))) g.val
        intro γ
        dsimp only [v]
        rw [←variable_norm_sum_rational_inv T.eval γ g.val t]
        exact (hbd₁ (rationalGL N K γ*g.val) t hle).2.trans_eq (by ring)
      have he : (q^(3*N))⁻¹*q^((N:ℝ)*s.re)=q^ε₁ := by
        rw [←Real.rpow_natCast,←Real.rpow_neg hq.le,←Real.rpow_add hq]
        congr 1; dsimp [ε₁]; push_cast; ring
      have hp : 3*N≤P := by
        rw [Nat.mul_comm 3 N]
        exact Nat.mul_le_mul_left N (by omega)
      refine ⟨hsum,?_⟩
      calc
        _ ≤ (C₁*(q^(3*N))⁻¹)*quotientGLHeight g.val^(3*N)*q^((N:ℝ)*s.re) :=
          mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hq.le _)
        _ = quotientGLHeight g.val^(3*N)*(C₁*q^ε₁) := by rw [←he]; ring
        _ ≤ L*(C₁*q^ε₁) := mul_le_mul_of_nonneg_right (hpow _ hp) (mul_nonneg hC₁ (Real.rpow_nonneg hq.le _))
        _ ≤ L*W₀ t := by
          unfold W₀
          rw [Set.indicator_of_mem (show t∈{t : Idele K|Idele.moduleCharacter t≤1} from hle)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hW₂ t)) hL.le
    · have hsum := (hbd₂ g.val t hge).1
      have hbound : (∑' ξ : {x : Fin N→K // x≠0},‖T.eval (v ξ)‖)≤
          (C₂*(q^M)⁻¹)*quotientGLHeight g.val^P := by
        apply le_const_mul_quotientGLHeight_pow_of_rationalGL_le
          (mul_nonneg hC₂ (inv_nonneg.mpr (pow_nonneg hq.le _))) g.val
        intro γ
        dsimp only [v]
        rw [←variable_norm_sum_rational_inv T.eval γ g.val t]
        exact (hbd₂ (rationalGL N K γ*g.val) t hge).2.trans_eq (by dsimp [P]; ring)
      have he : (q^M)⁻¹*q^((N:ℝ)*s.re)=q^(-ε₂) := by
        rw [←Real.rpow_natCast,←Real.rpow_neg hq.le,←Real.rpow_add hq]
        congr 1; dsimp [ε₂]; ring
      refine ⟨hsum,?_⟩
      calc
        _ ≤ (C₂*(q^M)⁻¹)*quotientGLHeight g.val^P*q^((N:ℝ)*s.re) :=
          mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hq.le _)
        _ = quotientGLHeight g.val^P*(C₂*q^(-ε₂)) := by rw [←he]; ring
        _ ≤ L*(C₂*q^(-ε₂)) := mul_le_mul_of_nonneg_right (hpow _ le_rfl) (mul_nonneg hC₂ (Real.rpow_nonneg hq.le _))
        _ ≤ L*W₀ t := by
          unfold W₀
          rw [Set.indicator_of_mem (show t∈{t : Idele K|1≤Idele.moduleCharacter t} from hge)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hW₁ t)) hL.le
  have hd (ξ : {x : Fin N→K // x≠0}) :
      ‖test g (v ξ)*η.zetaTwist ((N:ℂ)*s) t‖ ≤
        (C/L*q^((N:ℝ)*s.re))*‖T.eval (v ξ)‖ := by
    rw [norm_mul,htw]
    have h := hdom g (v ξ)
    have hv : ‖test g (v ξ)‖≤C/L*‖T.eval (v ξ)‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hL]
      exact by simpa [mul_comm] using h
    calc
      _ ≤ C/L*‖T.eval (v ξ)‖*q^((N:ℝ)*s.re) :=
        mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hq.le _)
      _ = _ := by ring
  calc
    _ ≤ ∑' ξ : {x : Fin N→K // x≠0},
        ENNReal.ofReal ((C/L*q^((N:ℝ)*s.re))*‖T.eval (v ξ)‖) := by
      apply ENNReal.tsum_le_tsum
      intro ξ
      rw [←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hd ξ)
    _ = ENNReal.ofReal ((C/L*q^((N:ℝ)*s.re))*∑' ξ : {x : Fin N→K // x≠0},‖T.eval (v ξ)‖) := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) (hTsum.1.mul_left _),tsum_mul_left]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = C/L*((∑' ξ : {x : Fin N→K // x≠0},‖T.eval (v ξ)‖)*q^((N:ℝ)*s.re)) := by ring
        _ ≤ C/L*(L*W₀ t) := mul_le_mul_of_nonneg_left hTsum.2 (div_nonneg hC hL.le)
        _ = C*W₀ t := by field_simp

end TruthMines.Core.NumberTheory.Automorphic.Global
end
