/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteLocalRadialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenPotential
import Mathlib.Tactic

/-! # Finite-order radial representatives in the actual static charts

The true Euclidean two-dimensional representative is pulled back
by an affine contraction to the normal-first product plane.
The finite-order even radial lifting theorem applies there,
and a genuine locally affine smooth map restores the original
radial split and scale. This preserves the order and exponent on
the real three- and four-dimensional closed balls.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def staticHalfPack:(ℝ×ℝ)→L[ℝ]E₂:=
  (1/2:ℝ)•((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (stdBasis 0)+
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (stdBasis 1))

private theorem staticHalfPack_apply(p:ℝ×ℝ):
    staticHalfPack p=microscopicEuclidean (p.2/2,p.1/2):=by
  ext i
  fin_cases i <;> simp [staticHalfPack,stdBasis,microscopicEuclidean] <;> ring

private theorem staticHalfPack_norm_le:‖staticHalfPack‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [staticHalfPack_apply,one_mul]
  refine (microscopicEuclidean_norm_le _).trans ?_
  rw [abs_div,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ)),Prod.norm_def]
  have h₁:|p.1|≤max ‖p.1‖ ‖p.2‖:=by rw [←Real.norm_eq_abs];exact le_max_left _ _
  have h₂:|p.2|≤max ‖p.1‖ ‖p.2‖:=by rw [←Real.norm_eq_abs];exact le_max_right _ _
  linarith

private theorem staticHalfPack_translate (t:ℝ)(p:ℝ×ℝ):
    staticHalfPack p+microscopicEuclidean (t,0)=microscopicEuclidean (t+p.2/2,p.1/2):=by
  rw [staticHalfPack_apply]
  ext i
  fin_cases i <;> simp [microscopicEuclidean,add_comm]

private theorem exists_finiteLocal_native_radial
    {E X:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    (A:E→L[ℝ](X×ℝ))(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1)
    (U:BoundedHolder E₂ ℝ m α)(t b:ℝ)(hb:0<b)(hbcap:b≤1/8)
    (hA:∀z∈closedBall (0:E) b,‖(A z).1‖≤b∧ |(A z).2|≤b)
    (he:∀s d:ℝ, |s-t|≤2*b → |d|≤2*b →
      U (microscopicEuclidean (s,-d))=U (microscopicEuclidean (s,d))):
    ∃V:BoundedHolder E ℝ m α,
      EqOn V (fun z=>U (microscopicEuclidean (t+(A z).2,‖(A z).1‖))) (closedBall (0:E) b):=by
  let u:=BoundedHolder.affineHolder staticHalfPack (microscopicEuclidean (t,0))
    staticHalfPack_norm_le hα₁ U
  have hu(p:ℝ×ℝ):u p=U (microscopicEuclidean (t+p.2/2,p.1/2)):=by
    rw [BoundedHolder.affineHolder_apply,staticHalfPack_translate]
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
  obtain ⟨C,_,hLift⟩:=exists_finiteLocal_radial_bound (X:=X) m α hα hα₁
  obtain ⟨W,hW,_⟩:=hLift u 0 (2*b) (by positivity) (by linarith) hEven
  let D:E→L[ℝ](X×ℝ):=(2:ℝ)•A
  obtain ⟨φ,hφ,hφc,hφeq⟩:=exists_compact_smooth_extension
    (K:=closedBall (0:E) b) (U:=univ) (isCompact_closedBall _ _) isOpen_univ
    (subset_univ _) (f:=(D:E→X×ℝ)) (fun z _=>D.contDiff.contDiffAt)
  obtain ⟨K,_,hComp⟩:=exists_compactMap_Holder_bound (G:=ℝ) m α hα₁ hφ hφc
  obtain ⟨V,hV,_⟩:=hComp W
  refine ⟨V,?_⟩
  intro z hz
  have hAz:=hA z hz
  have hDü:φ z=D z:=(hφeq z hz).eq_of_nhds
  have hDz:D z=((2:ℝ)•(A z).1,2*(A z).2):=rfl
  have hDom:D z∈{w:X×ℝ|‖w.1‖≤2*b∧ |w.2-0|≤2*b}:=by
    rw [hDz]
    change ‖(2:ℝ)•(A z).1‖≤2*b∧ |2*(A z).2-0|≤2*b
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ)),
      sub_zero,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact ⟨mul_le_mul_of_nonneg_left hAz.1 (by norm_num),mul_le_mul_of_nonneg_left hAz.2 (by norm_num)⟩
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

/-- The actual three-dimensional finite-order radial potential profile,
with no loss of the derivative order or Hölder exponent. -/
theorem exists_finiteLocal_static_radial3 (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1)
    (U:BoundedHolder E₂ ℝ m α)(t b:ℝ)(hb:0<b)(hbcap:b≤1/8)
    (he:∀s d:ℝ, |s-t|≤2*b → |d|≤2*b →
      U (microscopicEuclidean (s,-d))=U (microscopicEuclidean (s,d))):
    ∃V:BoundedHolder E₃ ℝ m α,EqOn V ((U:E₂→ℝ)∘staticCornerRadialInput3 t) (closedBall 0 b):=by
  have hA:∀z∈closedBall (0:E₃) b,‖(radialSplit z).1‖≤b∧ |(radialSplit z).2|≤b:=by
    intro z hz
    have hnorm:‖z‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have J:=radialSplit3_norm_sq z
    change ‖radialProj z‖≤b∧ |z 2|≤b
    constructor
    · have h:‖radialProj z‖≤‖z‖:=by
        nlinarith [J,norm_nonneg z,norm_nonneg (radialProj z),sq_nonneg (z 2)]
      exact h.trans hnorm
    · have h:|z 2|≤‖z‖:=by
        nlinarith [J,norm_nonneg z,abs_nonneg (z 2),sq_abs (z 2),sq_nonneg ‖radialProj z‖]
      exact h.trans hnorm
  exact exists_finiteLocal_native_radial radialSplit m α hα hα₁ U t b hb hbcap hA he

/-- The actual four-dimensional finite-order radial potential profile,
including the genuine radial axis. -/
theorem exists_finiteLocal_static_radial4 (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1)
    (U:BoundedHolder E₂ ℝ m α)(t b:ℝ)(hb:0<b)(hbcap:b≤1/8)
    (he:∀s d:ℝ, |s-t|≤2*b → |d|≤2*b →
      U (microscopicEuclidean (s,-d))=U (microscopicEuclidean (s,d))):
    ∃V:BoundedHolder E₄ ℝ m α,EqOn V ((U:E₂→ℝ)∘staticCornerRadialInput4 t) (closedBall 0 b):=by
  have hA:∀z∈closedBall (0:E₄) b,‖(radialSplit4 z).1‖≤b∧ |(radialSplit4 z).2|≤b:=by
    intro z hz
    have hnorm:‖z‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have J:=radialSplit4_norm_sq z
    change ‖radialProj4 z‖≤b∧ |z 3|≤b
    constructor
    · have h:‖radialProj4 z‖≤‖z‖:=by
        nlinarith [J,norm_nonneg z,norm_nonneg (radialProj4 z),sq_nonneg (z 3)]
      exact h.trans hnorm
    · have h:|z 3|≤‖z‖:=by
        nlinarith [J,norm_nonneg z,abs_nonneg (z 3),sq_abs (z 3),sq_nonneg ‖radialProj4 z‖]
      exact h.trans hnorm
  exact exists_finiteLocal_native_radial radialSplit4 m α hα hα₁ U t b hb hbcap hA he

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
