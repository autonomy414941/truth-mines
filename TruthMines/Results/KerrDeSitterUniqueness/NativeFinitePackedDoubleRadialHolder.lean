/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteLocalDoubleRadialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Quantitative double radial lift in an actual Euclidean chart

The fixed half-scale converts the Euclidean two-dimensional
representative to the ordinary product norm. A fixed compact
smooth extension of twice the given linear block map restores
the original radius; its norm estimate is independent of each
admitted small ball. No loss of order or exponent occurs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private def doubleHalfPack:(ℝ×ℝ)→L[ℝ]E₂:=
  (1/2:ℝ)•((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (stdBasis 0)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (stdBasis 1))

private theorem doubleHalfPack_apply(p:ℝ×ℝ):
    doubleHalfPack p=microscopicEuclidean (p.1/2,p.2/2):=by
  ext i
  fin_cases i <;> simp [doubleHalfPack,stdBasis,microscopicEuclidean] <;> ring

private theorem doubleHalfPack_norm_le:‖doubleHalfPack‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [doubleHalfPack_apply,one_mul]
  refine (microscopicEuclidean_norm_le _).trans ?_
  rw [abs_div,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ)),Prod.norm_def]
  have h₁:|p.1|≤max ‖p.1‖ ‖p.2‖:=by rw [←Real.norm_eq_abs];exact le_max_left _ _
  have h₂:|p.2|≤max ‖p.1‖ ‖p.2‖:=by rw [←Real.norm_eq_abs];exact le_max_right _ _
  linarith

/-- Quantitative actual double-radius composition through any
fixed linear contraction into the two radial blocks. The same
constant works for every local input and every radius at most 1/8. -/
theorem exists_finiteLocal_packed_doubleRadial_bound
    {E X Y:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    [NormedAddCommGroup Y][InnerProductSpace ℝ Y][FiniteDimensional ℝ Y][Nontrivial Y]
    (A:E→L[ℝ](X×Y))(hA:‖A‖≤1)(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(b:ℝ),0 < b → b ≤ 1/8 →
      (∀x y, |x|≤b → |y|≤b → U (microscopicEuclidean (-x,y))=U (microscopicEuclidean (x,y)))→
      (∀x y, |x|≤b → |y|≤b → U (microscopicEuclidean (x,-y))=U (microscopicEuclidean (x,y)))→
      ∃V:BoundedHolder E ℝ m α,
        EqOn V (fun z=>U (microscopicEuclidean (‖(A z).1‖,‖(A z).2‖))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=by
  obtain ⟨B,hB,hLift⟩:=exists_finiteLocal_doubleRadial_bound (X:=X) (Y:=Y) m α hα hα₁
  let D:E→L[ℝ](X×Y):=(2:ℝ)•A
  obtain ⟨φ,hφ,hφc,hφeq⟩:=exists_compact_smooth_extension
    (K:=closedBall (0:E) 1) (U:=univ) (isCompact_closedBall _ _) isOpen_univ
    (subset_univ _) (f:=(D:E→X×Y)) (fun z _=>D.contDiff.contDiffAt)
  obtain ⟨K,hK,hComp⟩:=exists_compactMap_Holder_bound (G:=ℝ) m α hα₁ hφ hφc
  refine ⟨2*K*B,by positivity,?_⟩
  intro U b hb hbc hx hy
  let u:=BoundedHolder.affineHolder doubleHalfPack 0 doubleHalfPack_norm_le hα₁ U
  have hu(p:ℝ×ℝ):u p=U (microscopicEuclidean (p.1/2,p.2/2)):=by
    rw [BoundedHolder.affineHolder_apply,add_zero,doubleHalfPack_apply]
  have huNorm:‖u‖≤2*‖U‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
  have hEx(x y:ℝ)(hx':|x|≤2*b)(hy':|y|≤2*b):u (-x,y)=u (x,y):=by
    rw [hu,hu,neg_div]
    apply hx
    · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith
    · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith
  have hEy(x y:ℝ)(hx':|x|≤2*b)(hy':|y|≤2*b):u (x,-y)=u (x,y):=by
    rw [hu,hu,neg_div]
    apply hy
    · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith
    · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith
  obtain ⟨W,hW,hWnorm⟩:=hLift u (2*b) (by positivity) (by linarith) hEx hEy
  obtain ⟨V,hV,hVnorm⟩:=hComp W
  refine ⟨V,?_,?_⟩
  · intro z hz
    have hzb:‖z‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have hAz:‖A z‖≤b:=by
      calc
        ‖A z‖≤‖A‖*‖z‖:=A.le_opNorm z
        _≤1*‖z‖:=mul_le_mul_of_nonneg_right hA (norm_nonneg z)
        _≤b:=by simpa using hzb
    have h1:‖(A z).1‖≤b:=by
      rw [Prod.norm_def] at hAz
      exact (le_max_left _ _).trans hAz
    have h2:‖(A z).2‖≤b:=by
      rw [Prod.norm_def] at hAz
      exact (le_max_right _ _).trans hAz
    have hb1:b≤1:=hbc.trans (by norm_num)
    have hφz:φ z=D z:=(hφeq z (closedBall_subset_closedBall hb1 hz)).eq_of_nhds
    have hDz:D z=((2:ℝ)•(A z).1,(2:ℝ)•(A z).2):=rfl
    have hDom:D z∈{w:X×Y|‖w.1‖≤2*b∧‖w.2‖≤2*b}:=by
      rw [hDz]
      change ‖(2:ℝ)•(A z).1‖≤2*b∧‖(2:ℝ)•(A z).2‖≤2*b
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      exact ⟨mul_le_mul_of_nonneg_left h1 (by norm_num),mul_le_mul_of_nonneg_left h2 (by norm_num)⟩
    rw [congrFun hV z,Function.comp_apply,hφz,hW hDom]
    change u (‖(D z).1‖,‖(D z).2‖)=_
    rw [hu,hDz]
    have H1:‖(2:ℝ)•(A z).1‖/2=‖(A z).1‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      ring
    have H2:‖(2:ℝ)•(A z).2‖/2=‖(A z).2‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      ring
    rw [H1,H2]
  · calc
      ‖V‖≤K*‖W‖:=hVnorm
      _≤K*(B*‖u‖):=mul_le_mul_of_nonneg_left hWnorm hK
      _≤K*(B*(2*‖U‖)):=by gcongr
      _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
