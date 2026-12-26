/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Operators

/-!
# Isometries of direct integrals

A measurable family of linear isometries acts on square-integrable
sections. We require measurability only on sections, without any
operator-norm measurability hypothesis.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory

variable {Y E : Type} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : Measure Y}

public theorem fiber_isometry (A : Y → E →ₗᵢ[ℂ] E)
    (ha : ∀ f : Lp E 2 ν, AEStronglyMeasurable (fun y => A y (f y)) ν) :
    ∃ T : Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 ν, ∀ f, ∀ᵐ y ∂ν, (T f) y = A y (f y) := by
  have hm (f : Lp E 2 ν) : MemLp (fun y => A y (f y)) 2 ν :=
    (Lp.memLp f).congr_norm (ha f) (.of_forall fun y => ((A y).norm_map _).symm)
  let T (f : Lp E 2 ν) := (hm f).toLp _
  have he (f : Lp E 2 ν) : ∀ᵐ y ∂ν, T f y = A y (f y) := (hm f).coeFn_toLp
  have add (f g : Lp E 2 ν) : T (f+g) = T f + T g := by
    apply Lp.ext
    filter_upwards [he (f+g),Lp.coeFn_add (T f) (T g),Lp.coeFn_add f g,he f,he g]
      with y h₁ h₂ h₃ hf hg
    rw [h₁,h₂,h₃,Pi.add_apply, Pi.add_apply, hf,hg]
    exact map_add _ _ _
  have mul (a : ℂ) (f : Lp E 2 ν) : T (a • f) = a • T f := by
    apply Lp.ext
    filter_upwards [he (a • f), Lp.coeFn_smul a (T f), Lp.coeFn_smul a f, he f]
      with y h₁ h₂ h₃ hf
    rw [h₁,h₂,h₃,Pi.smul_apply, Pi.smul_apply, hf]
    exact map_smul _ _ _
  have hn (f : Lp E 2 ν) : ‖T f‖ = ‖f‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [he f] with y hy
    rw [hy, LinearIsometry.norm_map]
  exact ⟨⟨⟨⟨T,add⟩,mul⟩,hn⟩,he⟩

private def phaseIso (c : ℂ) (h : ‖c‖ = 1) : ℂ →ₗᵢ[ℂ] ℂ where
  toLinearMap := LinearMap.mul ℂ ℂ c
  norm_map' z := by
    change ‖c * z‖ = ‖z‖
    rw [norm_mul,h,one_mul]

public theorem phase_isometry (m : Y → ℂ) (hm : AEStronglyMeasurable m ν)
    (hn : ∀ y, ‖m y‖ = 1) :
    ∃ T : Multiplicity ν →ₗᵢ[ℂ] Multiplicity ν, ∀ f, ∀ᵐ y ∂ν, (T f) y = m y * f y :=
  fiber_isometry (fun y => phaseIso (m y) (hn y))
    (fun f => hm.mul (Lp.aestronglyMeasurable f))

end TruthMines.Results.TripleProductFiberObstruction
