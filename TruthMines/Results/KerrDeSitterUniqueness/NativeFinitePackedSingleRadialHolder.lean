/- SPDX-License-Identifier: MIT -/
module

import all TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteStaticRadialHolder
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # Quantitative single radial lifting in actual packed charts

The previous finite static radial construction is quantitative:
the bounded Hölder norm of the input half-pack is uniform in
the tangential center, and the final doubled block map admits
one fixed compact smooth extension independent of the actual
small radius. This leaves the previous public static APIs intact.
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

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- A fixed actual linear contraction into the radial and signed
blocks gives a quantitative finite-order local radial lift.
The constant is uniform in the tangential center, input norm,
and each admitted radius; axes are included in the equality. -/
theorem exists_finiteLocal_packed_singleRadial_bound
    {E X:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    (A:E→L[ℝ](X×ℝ))(hA:‖A‖≤1)(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder E₂ ℝ m α)(t b:ℝ),0 < b → b ≤ 1/8 →
      (∀s d, |s-t|≤b → |d|≤b →
        U (microscopicEuclidean (s,-d))=U (microscopicEuclidean (s,d)))→
      ∃V:BoundedHolder E ℝ m α,
        EqOn V (fun z=>U (microscopicEuclidean (t+(A z).2,‖(A z).1‖))) (closedBall 0 b)∧
        ‖V‖≤C*‖U‖:=by
  obtain ⟨B,hB,hLift⟩:=exists_finiteLocal_radial_bound (X:=X) m α hα hα₁
  let D:E→L[ℝ](X×ℝ):=(2:ℝ)•A
  obtain ⟨φ,hφ,hφc,hφeq⟩:=exists_compact_smooth_extension
    (K:=closedBall (0:E) 1) (U:=univ) (isCompact_closedBall _ _) isOpen_univ
    (subset_univ _) (f:=(D:E→X×ℝ)) (fun z _=>D.contDiff.contDiffAt)
  obtain ⟨K,hK,hComp⟩:=exists_compactMap_Holder_bound (G:=ℝ) m α hα₁ hφ hφc
  refine ⟨2*K*B,by positivity,?_⟩
  intro U t b hb hbc he
  let u:=BoundedHolder.affineHolder staticHalfPack (microscopicEuclidean (t,0))
    staticHalfPack_norm_le hα₁ U
  have hu(p:ℝ×ℝ):u p=U (microscopicEuclidean (t+p.2/2,p.1/2)):=by
    rw [BoundedHolder.affineHolder_apply,staticHalfPack_translate]
  have huNorm:‖u‖≤2*‖U‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
  have hEven(x y:ℝ)(hx:|x|≤2*b)(hy:|y-0|≤2*b):u (-x,y)=u (x,y):=by
    rw [hu,hu]
    change U (microscopicEuclidean (t+y/2,(-x)/2))=U (microscopicEuclidean (t+y/2,x/2))
    rw [neg_div]
    apply he
    · rw [show t+y/2-t=y/2 by ring,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      rw [sub_zero] at hy
      linarith
    · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      linarith
  obtain ⟨W,hW,hWnorm⟩:=hLift u 0 (2*b) (by positivity) (by linarith) hEven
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
    have h2:|(A z).2|≤b:=by
      rw [←Real.norm_eq_abs]
      rw [Prod.norm_def] at hAz
      exact (le_max_right _ _).trans hAz
    have hb1:b≤1:=hbc.trans (by norm_num)
    have hDü:φ z=D z:=(hφeq z (closedBall_subset_closedBall hb1 hz)).eq_of_nhds
    have hDz:D z=((2:ℝ)•(A z).1,2*(A z).2):=rfl
    have hDom:D z∈{w:X×ℝ|‖w.1‖≤2*b∧ |w.2-0|≤2*b}:=by
      rw [hDz]
      change ‖(2:ℝ)•(A z).1‖≤2*b∧ |2*(A z).2-0|≤2*b
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ)),
        sub_zero,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      exact ⟨mul_le_mul_of_nonneg_left h1 (by norm_num),mul_le_mul_of_nonneg_left h2 (by norm_num)⟩
    rw [congrFun hV z,Function.comp_apply,hDü,hW hDom]
    change u (‖(D z).1‖,(D z).2)=_
    rw [hu,hDz]
    have H:(t+2*(A z).2/2,‖(2:ℝ)•(A z).1‖/2)=(t+(A z).2,‖(A z).1‖):=by
      apply Prod.ext
      · change t+2*(A z).2/2=t+(A z).2
        ring
      · change ‖(2:ℝ)•(A z).1‖/2=‖(A z).1‖
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        ring
    rw [H]
  · calc
      ‖V‖≤K*‖W‖:=hVnorm
      _≤K*(B*‖u‖):=mul_le_mul_of_nonneg_left hWnorm hK
      _≤K*(B*(2*‖U‖)):=by gcongr
      _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
