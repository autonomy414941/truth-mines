/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFinitePackedDoubleRadialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFinitePackedSingleRadialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean6
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean26
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialEuclidean61
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLiftCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityHarnackWindow
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import Mathlib.Tactic

/-! # Concrete finite-order quantitative radial transfers

The verified no-loss packed estimates apply to the literal Euclidean
blocks used by the physical equations. Their ordinary product norms
are controlled by the true squared Euclidean coordinate sums. The
normal-first input is obtained by the actual coordinate swap, with
a uniform bounded Hölder norm. No field estimates are assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₇" => EuclideanSpace ℝ (Fin 7)
local notation "E₈" => EuclideanSpace ℝ (Fin 8)

private theorem product_contraction_of_norm_sq
    {E X Y:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (A:E→L[ℝ]X)(B:E→L[ℝ]Y)(h:∀z,‖A z‖^2+‖B z‖^2=‖z‖^2):
    ‖A.prod B‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change max ‖A z‖ ‖B z‖≤‖z‖
  apply max_le
  · nlinarith [h z,sq_nonneg ‖B z‖,norm_nonneg (A z),norm_nonneg z]
  · nlinarith [h z,sq_nonneg ‖A z‖,norm_nonneg (B z),norm_nonneg z]

private theorem lift22_block_contraction:‖radialProj22Left.prod radialProj22Right‖≤1:=by
  apply product_contraction_of_norm_sq
  intro z
  rw [radialProj22Left_norm_sq,radialProj22Right_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2+(z 3^2)))
  ring

/-- Literal 22 finite-order local lift, with a constant before
all input representatives and admitted radii. -/
theorem exists_finiteLocal_lift22_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (d,-s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₄ ℝ m α,
        EqOn V (lift22 (U∘microscopicEuclidean)) (closedBall 0 b)∧‖V‖≤C*‖U‖:=
  exists_finiteLocal_packed_doubleRadial_bound (radialProj22Left.prod radialProj22Right)
    lift22_block_contraction m α hα hα₁

private theorem lift6_block_contraction:‖radialProj6Left.prod radialProj6Right‖≤1:=by
  apply product_contraction_of_norm_sq
  intro z
  rw [radialProj6Left_norm_sq,radialProj6Right_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2+(z 3^2+(z 4^2+(z 5^2)))))
  ring

/-- Literal 6 finite-order local lift, with a constant before
all input representatives and admitted radii. -/
theorem exists_finiteLocal_lift6_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (d,-s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₆ ℝ m α,
        EqOn V (lift6 (U∘microscopicEuclidean)) (closedBall 0 b)∧‖V‖≤C*‖U‖:=
  exists_finiteLocal_packed_doubleRadial_bound (radialProj6Left.prod radialProj6Right)
    lift6_block_contraction m α hα hα₁

private theorem lift26_block_contraction:‖radialProj26Left.prod radialProj26Right‖≤1:=by
  apply product_contraction_of_norm_sq
  intro z
  rw [radialProj26Left_norm_sq,radialProj26Right_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2+(z 3^2+(z 4^2+(z 5^2+(z 6^2+(z 7^2)))))))
  ring

/-- Literal 26 finite-order local lift, with a constant before
all input representatives and admitted radii. -/
theorem exists_finiteLocal_lift26_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      (∀d s,|d|≤b→|s|≤b→U (microscopicEuclidean (d,-s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₈ ℝ m α,
        EqOn V (lift26 (U∘microscopicEuclidean)) (closedBall 0 b)∧‖V‖≤C*‖U‖:=
  exists_finiteLocal_packed_doubleRadial_bound (radialProj26Left.prod radialProj26Right)
    lift26_block_contraction m α hα hα₁

private theorem normal_first_swap_norm:‖axisNormalSwapIso.toContinuousLinearMap‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖axisNormalSwapIso z‖≤1*‖z‖
  rw [axisNormalSwapIso.norm_map,one_mul]

private theorem normal_first_swap_apply (d s:ℝ):
    axisNormalSwapIso (microscopicEuclidean (d,s))=microscopicEuclidean (s,d):=by
  rw [axisNormalSwapIso_apply,axisNormalSwap_apply]
  rfl

/-- Normal-first finite quantitative radial lift with an actual
tangential center, obtained by the canonical Euclidean swap. -/
theorem exists_finiteLocal_normal_first_radial_bound
    {E X:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    (A:E→L[ℝ](X×ℝ))(hA:‖A‖≤1)(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(t b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s-t|≤b→
        U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E ℝ m α,
        EqOn V (fun z=>U (microscopicEuclidean (‖(A z).1‖,t+(A z).2))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_packed_singleRadial_bound A hA m α hα hα₁
  refine ⟨2*C,by positivity,?_⟩
  intro U t b hb hb8 he
  let W:=BoundedHolder.affineHolder axisNormalSwapIso.toContinuousLinearMap 0 normal_first_swap_norm hα₁ U
  have hW(s d:ℝ):W (microscopicEuclidean (s,d))=U (microscopicEuclidean (d,s)):=by
    rw [BoundedHolder.affineHolder_apply,add_zero]
    change U (axisNormalSwapIso (microscopicEuclidean (s,d)))=_
    rw [normal_first_swap_apply]
  have hWnorm:‖W‖≤2*‖U‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
  obtain ⟨V,hV,hVnorm⟩:=H W t b hb hb8 (fun s d hs hd=>by rw [hW,hW];exact he d s hd hs)
  refine ⟨V,?_,?_⟩
  · intro z hz
    exact (hV hz).trans (hW _ _)
  · calc
      ‖V‖≤C*‖W‖:=hVnorm
      _≤C*(2*‖U‖):=mul_le_mul_of_nonneg_left hWnorm hC
      _=_:=by ring

private theorem lift3_block_contraction:‖radialSplit‖≤1:=by
  unfold radialSplit
  apply product_contraction_of_norm_sq
  intro z
  change ‖radialProj z‖^2+|z 2|^2=‖z‖^2
  rw [radialNorm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2))
  ring

/-- Literal 3 normal-first finite local lift. -/
theorem exists_finiteLocal_lift3_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(t b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s-t|≤b→
        U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₃ ℝ m α,
        EqOn V (lift3 (fun p=>U (microscopicEuclidean (p.1,t+p.2)))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=
  exists_finiteLocal_normal_first_radial_bound radialSplit
    lift3_block_contraction m α hα hα₁

private theorem lift4_block_contraction:‖radialSplit4‖≤1:=by
  unfold radialSplit4
  apply product_contraction_of_norm_sq
  intro z
  change ‖radialProj4 z‖^2+|z 3|^2=‖z‖^2
  rw [radialNorm4_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2+(z 3^2)))
  ring

/-- Literal 4 normal-first finite local lift. -/
theorem exists_finiteLocal_lift4_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(t b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s-t|≤b→
        U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₄ ℝ m α,
        EqOn V (lift4 (fun p=>U (microscopicEuclidean (p.1,t+p.2)))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=
  exists_finiteLocal_normal_first_radial_bound radialSplit4
    lift4_block_contraction m α hα hα₁

private theorem lift61_block_contraction:‖radialSplit61‖≤1:=by
  unfold radialSplit61
  apply product_contraction_of_norm_sq
  intro z
  change ‖radialProj61 z‖^2+|z 6|^2=‖z‖^2
  rw [radialProj61_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change _=z 0^2+(z 1^2+(z 2^2+(z 3^2+(z 4^2+(z 5^2+(z 6^2))))))
  ring

/-- Literal 61 normal-first finite local lift. -/
theorem exists_finiteLocal_lift61_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(t b:ℝ),0<b→b≤1/8→
      (∀d s,|d|≤b→|s-t|≤b→
        U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s)))→
      ∃V:BoundedHolder E₇ ℝ m α,
        EqOn V (lift61 (fun p=>U (microscopicEuclidean (p.1,t+p.2)))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=
  exists_finiteLocal_normal_first_radial_bound radialSplit61
    lift61_block_contraction m α hα hα₁

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
