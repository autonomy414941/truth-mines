-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticHeckeGrowth4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunCompletion4

/-! # Horizontal growth for the actual entire reduced monogenic series

The monomial decomposition of the genuine quartic permutation character
controls the entire continuation, not merely the original Dirichlet
series. The identity theorem transports its product expression to the
critical strip. The finite actual conductor correction is bounded on
every positive strip.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set Filter Polynomial IntermediateField
open scoped Classical Topology BigOperators
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem exists_product_exp_bound4 {ι : Type*} (S : Finset ι)
    (F : ι→ℂ→ℂ) (Q : ℂ→Prop)
    (h : ∀ i ∈ S, ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s, Q s → ‖F i s‖≤C*Real.exp (M*|s.im|)) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s, Q s → ‖∏ i∈S,F i s‖≤C*Real.exp (M*|s.im|) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,zero_lt_one,le_rfl,fun s hs=>by simp⟩
  | insert i T hi ih =>
    obtain ⟨C,M,hC,hM,hbound⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨C',M',hC',hM',hbound'⟩ := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    refine ⟨C*C',M+M',mul_pos hC hC',add_nonneg hM hM',fun s hs=>?_⟩
    rw [Finset.prod_insert hi,norm_mul]
    calc
      _ ≤ (C*Real.exp (M*|s.im|))*(C'*Real.exp (M'*|s.im|)) :=
        mul_le_mul (hbound s hs) (hbound' s hs) (norm_nonneg _) (by positivity)
      _ = (C*C')*(Real.exp (M*|s.im|)*Real.exp (M'*|s.im|)) := by ring
      _ = _ := by rw [←Real.exp_add,add_mul]

private theorem entire_eq_of_right4 {F G : ℂ→ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 1<s.re → F s=G s) : F=G := by
  have h₁ : AnalyticOnNhd ℂ F univ := fun z _=>hF.analyticAt z
  have h₂ : AnalyticOnNhd ℂ G univ := fun z _=>hG.analyticAt z
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ
    (mem_univ (2:ℂ)) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1:ℝ)<(2:ℂ).re by norm_num)] with z hz
      exact h z hz)
  exact funext fun z=>he (mem_univ z)

theorem quarticRelativeZeta_horizontal4 (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K=4) (L : ℂ→ℂ)
    (hL : Differentiable ℂ L) (hEq : ∀ s : ℂ, 1<s.re → L s=dedekindZeta K s/riemannZeta s)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, a≤s.re → s.re≤b → quarticHorizontalPhase4 s →
      ‖L s‖≤C*Real.exp (M*|s.im|) := by
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let E := j.fieldRange
  let F : IntermediateField ℚ ℂ := ⊥
  let e := j.equivFieldRange
  let q : ℚ ≃ₐ[ℚ] F := (IntermediateField.botEquiv ℚ ℂ).symm
  let : NumberField E := NumberField.of_ringEquiv _ _ e.toRingEquiv
  let : NumberField F := NumberField.of_ringEquiv _ _ q.toRingEquiv
  have hf : F≤E := bot_le
  let := incAlg hf
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _=>rfl
  have hd : Module.finrank ℚ F=1 := IntermediateField.finrank_bot
  have he : Module.finrank ℚ E=4 := e.toLinearEquiv.finrank_eq.symm.trans hK
  have hr : Module.finrank F E=4 := by
    have h := Module.finrank_mul_finrank ℚ F E
    rw [hd,one_mul,he] at h
    exact h
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  obtain ⟨I,fI,A,hNA,ψ,hψ,hprod⟩ := quartic_relative_zeta_heckeProduct hf hr
  let := fI
  let (i : I) : NumberField (A i) := hNA i
  let G := fun s : ℂ => ∏ i,(ψ i).L ∅ s
  have hG : Differentiable ℂ G := by
    apply Differentiable.fun_finsetProd
    intro i _ z
    exact ((ψ i).L_analytic_proof ∅ z (fun h=>False.elim (hψ i h))).differentiableAt
  have hLG : L=G := entire_eq_of_right4 hL hG (fun s hs=>by
    dsimp only [G]
    rw [hEq s hs,←hprod s hs,←Artin.Dedekind.transport e.toRingEquiv,
      ←Artin.Dedekind.transport q.toRingEquiv,dedekindZeta_rat hs])
  obtain ⟨C,M,hC,hM,hbound⟩ := exists_product_exp_bound4 Finset.univ
    (fun i s=>(ψ i).L ∅ s) (fun s=>a≤s.re ∧ s.re≤b ∧ quarticHorizontalPhase4 s)
    (fun i _=>by
      obtain ⟨C,M,hC,hM,h⟩ := exists_heckeL_horizontal_bound4 (ψ i) a b ha hab
      exact ⟨C,M,hC,hM,fun s hs=>h s hs.1 hs.2.1 hs.2.2⟩)
  exact ⟨C,M,hC,hM,fun s h₁ h₂ h₃=>by rw [hLG]; exact hbound s ⟨h₁,h₂,h₃⟩⟩

section Quartic
variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "E₀" => monogenicRationalAlgebra4 P
variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
local notation "C₀" => globalYunConductorCorrection4 P (quarticMonic4 a c)

/-- A finite polynomial Euler correction is bounded uniformly throughout the
positive half-plane, using its actual local coefficients. -/
theorem quarticConductorCorrection_bound4 :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 0≤s.re → ‖C₀ s‖≤C := by
  have h (v : FinPlace ℚ) :
      ∃ M : ℝ, 0<M ∧ ∀ s : ℂ, 0≤s.re →
        ‖(localOrderEulerNumerator4 P v (quarticMonic4 a c)).eval (localYunVariable4 v s)‖≤M := by
    let T := localOrderEulerNumerator4 P v (quarticMonic4 a c)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
      T.continuous.continuousOn
    refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun s hs=>?_⟩
    have hv : (1:ℝ)≤v.asIdeal.absNorm := by exact_mod_cast (rationalLocalAbsNorm_prime4 v).one_le
    have hz : ‖localYunVariable4 v s‖≤1 := by
      rw [localYunVariable4,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re,←Real.rpow_zero (v.asIdeal.absNorm:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hv (by linarith)
    exact (hM _ (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)).trans (le_max_right _ _)
  choose M hM hb using h
  refine ⟨∏ v∈localYunBadPrimes4 P (quarticMonic4 a c),M v,
    Finset.prod_pos fun v _=>hM v,fun s hs=>?_⟩
  rw [globalYunConductorCorrection4,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun v _=>hb v s hs)

/-- The actual entire extension agreeing with the reduced ideal-index
series has a uniform exponential bound on positive horizontal strips. -/
theorem quarticYun_positiveHorizontal4 (L : ℂ→ℂ) (hL : Differentiable ℂ L)
    (hD : ∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ=> (quarticReducedCoeffZ a c (m+1):ℂ)/
        ((m+1:ℕ):ℂ)^s) (L s))
    (x y : ℝ) (hx : 0<x) (hxy : x≤y) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, x≤s.re → s.re≤y → quarticHorizontalPhase4 s →
      ‖L s‖≤C*Real.exp (M*|s.im|) := by
  obtain ⟨Z,hZ,hEq⟩ := quarticRelativeZeta4 E₀ (quarticFieldDegree4 a c)
  have hF : L=fun s=>C₀ s*Z s := entire_eq_of_right4 hL
    ((globalYunConductorCorrection4_differentiable P (quarticMonic4 a c)).mul hZ) (fun s hs=>by
      rw [hEq s hs]
      exact (hD s hs).unique (quarticYunReduced4_hasSum a c hs))
  obtain ⟨C,M,hC,hM,hbound⟩ :=
    quarticRelativeZeta_horizontal4 E₀ (quarticFieldDegree4 a c) Z hZ hEq x y hx hxy
  obtain ⟨B,hB,hb⟩ := quarticConductorCorrection_bound4 a c
  refine ⟨B*C,M,mul_pos hB hC,hM,fun s hs₁ hs₂ hs=>?_⟩
  rw [hF,norm_mul]
  exact (mul_le_mul (hb s (hx.le.trans hs₁)) (hbound s hs₁ hs₂ hs)
    (norm_nonneg _) hB.le).trans_eq (by ring)

end Quartic
end TruthMines.Results.GL4BeyondEndoscopy
