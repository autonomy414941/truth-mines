module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionCosmology
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKerrEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiEinstein
import Mathlib.Tactic

/-! # Invariants of every actual equivariant model isometry
The existence of a specially normalized isometry does not establish
uniqueness of the frozen predicate. Here any isometry is compared
to the independently realized canonical model via an actual
conformal rectangle transition. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition

theorem model_area_strict(M:SubextremalKerrDeSitterParams):
    M.blackHoleArea<M.cosmologicalArea:=by
  have a:0<M.r_b:=M.r_m_nonneg.trans_lt M.r_m_lt_r_b
  have b:0<M.r_c:=a.trans M.r_b_lt_r_c
  have xi:0<kdsXiScalar M.Λ M.a:=by unfold kdsXiScalar;positivity [M.Λ_pos]
  have e:M.r_b^2<M.r_c^2:=by nlinarith [mul_pos (sub_pos.mpr M.r_b_lt_r_c) (add_pos b a)]
  unfold SubextremalKerrDeSitterParams.blackHoleArea SubextremalKerrDeSitterParams.cosmologicalArea
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (show M.r_b^2+M.a^2<M.r_c^2+M.a^2 by linarith) (by positivity)) xi

private theorem transport_to_realization {S T:Space}(P:ReducedConformalRouthianPackage S)
    {Ω:Set Vec4}{g:Sym2Field4}(A:IsEquivariantlyIsometricTo4 S Ω g)
    (B:IsEquivariantlyIsometricTo4 T Ω g)(J:ℝ)
    (hJ:∀ x∈Ioo 0 Real.pi,T.komarAngularMomentumSlice x=J):
    S.Λ=T.Λ∧
    ((S.horizonAreaLeft=T.horizonAreaLeft∧S.horizonAreaRight=T.horizonAreaRight∧P.J=J)∨
     (S.horizonAreaLeft=T.horizonAreaRight∧S.horizonAreaRight=T.horizonAreaLeft∧P.J= -J)):=by
  let I:=between A B
  obtain ⟨E⟩:=extension_exists I
  let x:ℝ:=Real.pi/2
  have a:0<Real.pi/2:=by linarith [Real.pi_pos]
  have b:Real.pi/2<Real.pi:=by linarith [Real.pi_pos]
  have hx:x∈Ioo 0 Real.pi:=⟨a,b⟩
  have hq:(affineMap E (x,x)).1∈Ioo 0 Real.pi:=(affine_interior E (show (x,x)∈Exterior from ⟨hx,hx⟩)).1
  have he:=komar_transport E x hx
  change _=sx E*T.komarAngularMomentumSlice (affineMap E (x,x)).1 at he
  rw [P.komar_const x hx,hJ _ hq] at he
  refine ⟨cosmology_eq E,?_⟩
  rcases horizon_order E with ⟨s,l,r⟩|⟨s,l,r⟩
  · exact Or.inl ⟨l,r,by simpa [s] using he⟩
  · exact Or.inr ⟨l,r,by simpa [s] using he⟩

theorem kerr_invariants (S:Space)(P:ReducedConformalRouthianPackage S)
    (M:SubextremalKerrDeSitterParams)(hA:Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M)):
    M.Λ=S.Λ∧S.horizonAreaLeft≠S.horizonAreaRight∧
    min S.horizonAreaLeft S.horizonAreaRight=M.blackHoleArea∧
    max S.horizonAreaLeft S.horizonAreaRight=M.cosmologicalArea∧
    (if S.horizonAreaLeft<S.horizonAreaRight then M.komarAngularMomentum else -M.komarAngularMomentum)=P.J:=by
  obtain ⟨A⟩:=hA
  obtain ⟨T,hΛ,hL,hR,hJ,⟨B⟩⟩:=ModelRealization.Kerr.exists_realized M
  obtain ⟨h,e⟩:=transport_to_realization P A B M.komarAngularMomentum hJ
  refine ⟨(h.trans hΛ).symm,?_⟩
  have a:=model_area_strict M
  rcases e with ⟨l,r,j⟩|⟨l,r,j⟩
  · rw [l,r,hL,hR]
    simp [a,a.ne,min_eq_left a.le,max_eq_right a.le,j]
  · rw [l,r,hL,hR]
    simp [a,a.ne',not_lt_of_ge a.le,min_eq_right a.le,max_eq_left a.le,j]

private theorem nariai_komar_nonneg(M:KerrNariaiParams):0≤M.komarAngularMomentum:=by
  have e:Real.sqrt 3<2:=by
    nlinarith [Real.sq_sqrt (show 0≤(3:ℝ) by norm_num),Real.sqrt_nonneg (3:ℝ)]
  have t:M.s_p^2<1:=M.sub_ultracold.trans (by linarith)
  unfold KerrNariaiParams.komarAngularMomentum
  exact div_nonneg (by positivity [M.s_p_nonneg,sub_nonneg.mpr t.le])
    (mul_nonneg M.Λ_pos.le (sq_nonneg _))

theorem nariai_invariants(S:Space)(P:ReducedConformalRouthianPackage S)
    (M:KerrNariaiParams)(hA:Nonempty (IsEquivariantlyIsometricToKerrNariai4 S M)):
    M.Λ=S.Λ∧S.horizonAreaLeft=M.horizonArea∧S.horizonAreaRight=M.horizonArea∧
      M.komarAngularMomentum=|P.J|:=by
  obtain ⟨A⟩:=hA
  obtain ⟨T,hΛ,hL,hR,hJ,⟨B⟩⟩:=ModelRealization.Nariai.exists_realized M
  obtain ⟨h,e⟩:=transport_to_realization P A B M.komarAngularMomentum hJ
  refine ⟨(h.trans hΛ).symm,?_⟩
  rcases e with ⟨l,r,j⟩|⟨l,r,j⟩
  · exact ⟨l.trans hL,r.trans hR,by rw [j,abs_of_nonneg (nariai_komar_nonneg M)]⟩
  · exact ⟨l.trans hR,r.trans hL,by rw [j,abs_neg,abs_of_nonneg (nariai_komar_nonneg M)]⟩

end TruthMines.Results.KerrDeSitterUniqueness.Transition
