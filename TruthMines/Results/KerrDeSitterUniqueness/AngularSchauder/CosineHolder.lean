/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosinePolynomial
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularKernel
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Native bounded Hölder representatives of cosine polynomials -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ
variable {m : ℕ} {α : ℝ≥0}

private def powerHolder (hα : α ≤ 1) (u : BoundedHolder Plane ℝ m α) : ℕ → BoundedHolder Plane ℝ m α
  | 0 => BoundedHolder.const 1
  | n+1 => BoundedHolder.mulHolder hα (powerHolder hα u n) u

private theorem powerHolder_apply (hα : α ≤ 1) (u : BoundedHolder Plane ℝ m α)
    (n : ℕ) (z : Plane) : powerHolder hα u n z = u z^n := by
  induction n with
  | zero => simp [powerHolder]
  | succ n ih => simp [powerHolder,pow_succ,ih]

private def cosXHolder (hα : α ≤ 1) : BoundedHolder Plane ℝ m α :=
  BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα (cosHolder m α hα)

private def cosYHolder (hα : α ≤ 1) : BoundedHolder Plane ℝ m α :=
  BoundedHolder.affineHolder (ContinuousLinearMap.snd ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hα (cosHolder m α hα)

private def monomialBH (hα : α ≤ 1) (a b : ℕ) : BoundedHolder Plane ℝ m α :=
  BoundedHolder.mulHolder hα (powerHolder hα (cosXHolder hα) a) (powerHolder hα (cosYHolder hα) b)

private theorem monomialBH_coe (hα : α ≤ 1) (a b : ℕ) :
    (monomialBH (m := m) hα a b : Plane → ℝ) = cosineMonomial a b := by
  funext z
  simp [monomialBH,powerHolder_apply,cosXHolder,cosYHolder,cosineMonomial]

/-- The native finite-order representative of the actual cosine monomial. -/
@[no_expose] def cosineMonomialHolder (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (a b : ℕ) :
    EvenPeriodic2 m α := by
  refine ⟨monomialBH hα a b,?_⟩
  rw [mem_evenPeriodicSubmodule2_iff,monomialBH_coe]
  exact (cosineMonomial_mem a b).period_even

@[simp] theorem cosineMonomialHolder_apply (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1)
    (a b : ℕ) (z : Plane) : cosineMonomialHolder m α hα a b z = cosineMonomial a b z :=
  congrFun (monomialBH_coe hα a b) z

/-- Every actual cosine polynomial has a native representative at every
finite differentiability order. -/
theorem IsCosinePolynomial.exists_holder {f : Plane → ℝ} (hf : IsCosinePolynomial f)
    (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ u : EvenPeriodic2 m α, (u : Plane → ℝ) = f := by
  apply hf.induction
  · intro a b
    exact ⟨cosineMonomialHolder m α hα a b,funext (cosineMonomialHolder_apply m α hα a b)⟩
  · exact ⟨0,rfl⟩
  · intro f g hf hg
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    refine ⟨u+v,?_⟩
    funext x
    rw [EvenPeriodic2.add_apply,hu,hv]
    rfl
  · intro c f hf
    obtain ⟨u,hu⟩ := hf
    refine ⟨c • u,?_⟩
    funext x
    rw [EvenPeriodic2.smul_apply,hu]
    rfl

/-- Cosine-polynomial shift by a half-period of the first or second
coordinate is again in the same genuine polynomial class. -/
theorem IsCosinePolynomial.translate_pole {f : Plane → ℝ} (hf : IsCosinePolynomial f)
    (s t : Bool) : IsCosinePolynomial (fun z => f (z.1+(if s then Real.pi else 0),
      z.2+(if t then Real.pi else 0))) := by
  apply hf.induction
  · intro a b
    have h := cosineMonomial_mem a b
    cases s <;> cases t
    · simpa using h
    · have hh : IsCosinePolynomial (((-1:ℝ)^b) • cosineMonomial a b) :=
        cosinePolynomialSpace.smul_mem _ h
      convert hh using 1
      funext z
      simp only [cosineMonomial,Bool.false_eq_true,ite_false,ite_true,add_zero,Real.cos_add_pi,Pi.smul_apply,smul_eq_mul]
      rw [show (-Real.cos z.2)^b = (-1:ℝ)^b*Real.cos z.2^b by rw [← mul_pow]; simp]
      ring
    · have hh : IsCosinePolynomial (((-1:ℝ)^a) • cosineMonomial a b) :=
        cosinePolynomialSpace.smul_mem _ h
      convert hh using 1
      funext z
      simp only [cosineMonomial,Bool.false_eq_true,ite_false,ite_true,add_zero,Real.cos_add_pi,Pi.smul_apply,smul_eq_mul]
      rw [show (-Real.cos z.1)^a = (-1:ℝ)^a*Real.cos z.1^a by rw [← mul_pow]; simp]
      ring
    · have hh : IsCosinePolynomial (((-1:ℝ)^a*(-1:ℝ)^b) • cosineMonomial a b) :=
        cosinePolynomialSpace.smul_mem _ h
      convert hh using 1
      funext z
      simp only [cosineMonomial,ite_true,Real.cos_add_pi,Pi.smul_apply,smul_eq_mul]
      rw [show (-Real.cos z.1)^a = (-1:ℝ)^a*Real.cos z.1^a by rw [← mul_pow]; simp,
        show (-Real.cos z.2)^b = (-1:ℝ)^b*Real.cos z.2^b by rw [← mul_pow]; simp]
      ring
  · exact cosinePolynomialSpace.zero_mem
  · intro f g hf hg
    exact cosinePolynomialSpace.add_mem hf hg
  · intro c f hf
    exact cosinePolynomialSpace.smul_mem c hf

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
