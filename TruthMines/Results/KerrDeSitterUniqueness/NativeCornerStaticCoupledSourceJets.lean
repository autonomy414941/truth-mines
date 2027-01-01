/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenConformalC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHigherWeakSchauder
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEvenNeumannReflectionC1
import Mathlib.Tactic

/-! # Actual polynomial and smooth coefficient sources of the static system

The squared kinetic term of an even C¹ field is unchanged by the
normal fold; on the signed strip it is the actual polynomial in its
first coordinate derivatives. The ordinary bounded Hölder algebra
and a smooth target cutoff on a genuine compact range then give the
required potential, reciprocal, drift and kinetic sources at finite
orders. No differentiation of the nonsmooth fold or boundary
regularity is inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem evenNormalReflect_basis_zero:
    evenNormalReflect (stdBasis 0)=stdBasis 0:=by
  ext i
  fin_cases i
  · exact (evenNormalReflect_coords (stdBasis 0)).1
  · change (evenNormalReflect (stdBasis 0)) 1=stdBasis 0 1
    rw [(evenNormalReflect_coords (stdBasis 0)).2]
    simp [stdBasis]

private theorem evenNormalReflect_basis_one:
    evenNormalReflect (stdBasis 1)= -stdBasis 1:=by
  ext i
  fin_cases i
  · change (evenNormalReflect (stdBasis 1)) 0= -(stdBasis (1:Fin 2) 0)
    rw [(evenNormalReflect_coords (stdBasis 1)).1]
    simp [stdBasis]
  · exact (evenNormalReflect_coords (stdBasis 1)).2

/-- The genuine folded kinetic term is the polynomial in the two
actual first derivatives on the original signed strip. The proof
uses reflection of the derivative, not differentiability of abs at
the edge. -/
theorem staticCorner_even_fold_gradient_sq {r:ℝ}(h:E₂→ℝ)
    (hh:ContDiffOn ℝ 1 h (nativeCornerStrip (-r) r))
    (he:∀z∈nativeCornerStrip (-r) r,h (evenNormalReflect z)=h z)
    {z:E₂}(hz:z∈nativeCornerStrip (-r) r):
    ‖fderiv ℝ h (evenNormalFold z)‖^2=∑i:Fin 2,(partialDeriv i h z)^2:=by
  have H(x:E₂):‖fderiv ℝ h x‖^2=gradSq h x:=gradientMagnitude_sq_eq_gradSq h x
  rw [evenNormalFold_piecewise]
  by_cases hs:z 1<0
  · rw [ite_eq_left hs,H]
    have hU:IsOpen (nativeCornerStrip (-r) r):=nativeCornerStrip_open _ _
    have hR:evenNormalReflect z∈nativeCornerStrip (-r) r:=evenNormalReflect_strip r hz
    have hD:DifferentiableAt ℝ h (evenNormalReflect z):=
      (hh.contDiffAt (hU.mem_nhds hR)).differentiableAt one_ne_zero
    have e:h=ᶠ[𝓝 z]h∘evenNormalReflect:=by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (he y hy).symm
    have D:fderiv ℝ h z=(fderiv ℝ h (evenNormalReflect z)).comp evenNormalReflect:=by
      rw [e.fderiv_eq]
      exact (hD.hasFDerivAt.comp z evenNormalReflect.hasFDerivAt).fderiv
    unfold gradSq
    apply Finset.sum_congr rfl
    intro i _
    change (fderiv ℝ h (evenNormalReflect z) (stdBasis i))^2=
      (fderiv ℝ h z (stdBasis i))^2
    rw [D,ContinuousLinearMap.comp_apply]
    fin_cases i
    · change (fderiv ℝ h (evenNormalReflect z) (stdBasis 0))^2=
        (fderiv ℝ h (evenNormalReflect z) (evenNormalReflect (stdBasis 0)))^2
      rw [evenNormalReflect_basis_zero]
    · change (fderiv ℝ h (evenNormalReflect z) (stdBasis 1))^2=
        (fderiv ℝ h (evenNormalReflect z) (evenNormalReflect (stdBasis 1)))^2
      rw [evenNormalReflect_basis_one,map_neg]
      ring
  · rw [ite_eq_right hs,H]
    rfl

/-- In genuine signed coordinates, the even conformal Poisson source
is a smooth expression in the actual first jet of the even regular
field and the value of the newly even conformal field. -/
theorem staticCornerEvenConformalSource_eq_jet {r:ℝ}(Λ Dstar:ℝ)(conf h:E₂→ℝ)
    (hh:ContDiffOn ℝ 1 h (nativeCornerStrip (-r) r))
    (he:∀z∈nativeCornerStrip (-r) r,h (evenNormalReflect z)=h z)
    {z:E₂}(hz:z∈nativeCornerStrip (-r) r):
    staticCornerEvenConformalSource Λ Dstar conf h z=
      -(∑i:Fin 2,(partialDeriv i h z)^2)-
        (2*Λ*Dstar*Real.exp (2*evenLineExtension conf z))/2:=by
  unfold staticCornerEvenConformalSource
  rw [staticCorner_even_fold_gradient_sq h hh he hz]
  rfl

variable {n m:ℕ} {α:ℝ≥0}

/-- Local smooth composition of an actual finite-order bounded Hölder
field, on a genuine compact set whose range lies in the smooth
target domain. A compact target cutoff is constructed; no smoothness
of the coefficient outside that open target domain is needed. -/
theorem exists_boundedHolder_smooth_postcomp_on_compact (hm:0<m)(hα:α≤1)
    {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (J:BoundedHolder (EuclideanSpace ℝ (Fin n)) A m α)
    {K:Set (EuclideanSpace ℝ (Fin n))}(hK:IsCompact K)
    {V:Set A}(hV:IsOpen V)(hmap:MapsTo (J:EuclideanSpace ℝ (Fin n)→A) K V)
    (F:A→ℝ)(hF:ContDiffOn ℝ ∞ F V):
    ∃G:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α,
      EqOn (G:EuclideanSpace ℝ (Fin n)→ℝ) (F∘J) K:=by
  let E:=EuclideanSpace ℝ (Fin n)
  have hJK:IsCompact ((J:E→A) '' K):=hK.image J.contDiff.continuous
  obtain ⟨Fext,hFt,hFc,hFe⟩:=exists_compact_smooth_extension hJK hV hmap.image_subset
    (fun p hp=>hF.contDiffAt (hV.mem_nhds hp))
  let FB:BoundedHolder A ℝ m α:=BoundedHolder.ofFun Fext (hasBoundedHolder_of_compactSupport hα hFt hFc)
  have hFB:(FB:A→ℝ)=Fext:=BoundedHolder.coe_ofFun _ _
  let D:=max 1 (2*‖J‖)
  have hD:1≤D:=le_max_left _ _
  have hJ:HolderJetBoundsOn m α D (J:E→A) univ:=by
    have H:=HolderJetBoundsOn.ofBoundedHolder J hα
    refine ⟨H.smooth,fun j hj x hx=>(H.norm_le j hj x hx).trans (le_max_right _ _),?_⟩
    intro j hj x hx y hy
    exact (H.norm_sub_le j hj x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  have hLip:LipschitzWith ‖J‖₊ (J:E→A):=by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (J.contDiff.differentiable (by exact_mod_cast hm.ne'))
    intro x
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one]
    exact ((J.norm_le_iff ‖J‖₊).1 le_rfl).1 1 (by omega) x
  obtain ⟨C,hC,hcomp⟩:=HolderJetBoundsOn.exists_comp_bound
    (E:=E) (F:=A) (G:=ℝ) m α D ‖J‖₊ hD
  have hFBJ:HolderJetBoundsOn m α (2*‖FB‖) Fext univ:=by
    rw [←hFB]
    exact HolderJetBoundsOn.ofBoundedHolder FB hα
  have H:=hcomp hJ hLip.lipschitzOnWith (mapsTo_univ _ _) (by positivity) hFBJ
  let G:=BoundedHolder.ofFun _ (H.hasBoundedHolder (by positivity))
  refine ⟨G,?_⟩
  intro x hx
  change G x=F (J x)
  rw [show G x=Fext (J x) from congrFun (BoundedHolder.coe_ofFun _ _) x]
  exact (hFe (J x) ⟨x,hx,rfl⟩).eq_of_nhds

/-- The true positive potential is ordinary bounded Hölder locally
at the order of the supplied bounded conformal representative. -/
theorem staticPotential_boundedHolder_on_compact (hm:0<m)(hα:α≤1)
    (Λ Dstar:ℝ)(σ:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α)
    {K:Set (EuclideanSpace ℝ (Fin n))}(hK:IsCompact K):
    ∃Q:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α,
      EqOn (Q:EuclideanSpace ℝ (Fin n)→ℝ) (fun z=>2*Λ*Dstar*Real.exp (2*σ z)) K:=by
  let F:ℝ→ℝ:=fun x=>2*Λ*Dstar*Real.exp (2*x)
  have hF:ContDiff ℝ ∞ F:=contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  exact exists_boundedHolder_smooth_postcomp_on_compact hm hα σ hK isOpen_univ
    (mapsTo_univ _ _) F hF.contDiffOn

/-- The reciprocal on a compact range of the actual positive
coefficient; the global bounded representative need not be a
reciprocal away from that range. -/
theorem positive_boundedHolder_reciprocal_on_compact (hm:0<m)(hα:α≤1)
    (g:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α)
    {K:Set (EuclideanSpace ℝ (Fin n))}(hK:IsCompact K)(hpos:∀x∈K,0<g x):
    ∃G:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α,
      EqOn (G:EuclideanSpace ℝ (Fin n)→ℝ) (fun x=>(g x)⁻¹) K:=by
  have hF:ContDiffOn ℝ ∞ (fun x:ℝ=>x⁻¹) (Ioi 0):=by
    have H:ContDiffOn ℝ ∞ (fun x:ℝ=>1/x) (Ioi (0:ℝ)):=
      (contDiffOn_const (c:=(1:ℝ))).div contDiffOn_id
        (fun x hx=>(show 0<x from hx).ne')
    simpa only [one_div] using H
  exact exists_boundedHolder_smooth_postcomp_on_compact hm hα g hK isOpen_Ioi hpos
    (fun x=>x⁻¹) hF

/-- The actual regular-field radial source loses at most one
derivative of the two bounded Holder representatives. The reciprocal
is constructed only on the genuine compact positive range. -/
theorem staticRegularSource_boundedHolder_on_compact (hα:α≤1)
    (g h:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ (m+1) α)
    (Q:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α)
    {K:Set (EuclideanSpace ℝ (Fin n))}(hK:IsCompact K)(hpos:∀x∈K,0<g x):
    ∃F:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α,
      EqOn (F:EuclideanSpace ℝ (Fin n)→ℝ)
        (fun z=> -Q z/2-∑i:Fin n,partialDeriv i (g:EuclideanSpace ℝ (Fin n)→ℝ) z*
          partialDeriv i (h:EuclideanSpace ℝ (Fin n)→ℝ) z/g z) K:=by
  obtain ⟨G,hG⟩:=positive_boundedHolder_reciprocal_on_compact (by omega:0<m+1) hα g hK hpos
  let G₀:=BoundedHolder.lowerCLM (Nat.le_succ m) hα G
  let P:(Fin n)→BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α:=fun i=>
    BoundedHolder.mulHolder hα (BoundedHolder.directionalCLM (stdBasis i) g)
      (BoundedHolder.mulHolder hα (BoundedHolder.directionalCLM (stdBasis i) h) G₀)
  let F:=-(1/2:ℝ) • Q-∑i:Fin n,P i
  refine ⟨F,?_⟩
  intro z hz
  change BoundedHolder.evalCLM (m:=m) (α:=α) z F=_
  have hG₀:G₀ z=(g z)⁻¹:=by
    change BoundedHolder.lowerCLM _ _ G z=_
    rw [BoundedHolder.lowerCLM_apply]
    exact hG hz
  unfold F P
  simp only [map_sub,map_sum,map_smul,BoundedHolder.evalCLM_apply,BoundedHolder.mulHolder_apply,
    BoundedHolder.directionalCLM_apply,hG₀,smul_eq_mul,partialDeriv]
  simp only [div_eq_mul_inv,mul_assoc]
  ring

/-- The polynomial kinetic source in signed coordinates also loses
at most one differentiability order; no norm or fold differentiability
is required to form it. -/
theorem staticConformalKineticSource_boundedHolder (hα:α≤1)
    (h:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ (m+1) α)
    (Q:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α):
    ∃F:BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α,
      (F:EuclideanSpace ℝ (Fin n)→ℝ)=
        (fun z=> -(∑i:Fin n,(partialDeriv i (h:EuclideanSpace ℝ (Fin n)→ℝ) z)^2)-Q z/2):=by
  let P (i:Fin n):BoundedHolder (EuclideanSpace ℝ (Fin n)) ℝ m α:=
    BoundedHolder.mulHolder hα (BoundedHolder.directionalCLM (stdBasis i) h)
      (BoundedHolder.directionalCLM (stdBasis i) h)
  let F:= -(∑i:Fin n,P i)-(1/2:ℝ) • Q
  refine ⟨F,?_⟩
  funext z
  change BoundedHolder.evalCLM (m:=m) (α:=α) z F=_
  unfold F P
  simp only [map_neg,map_sub,map_sum,map_smul,BoundedHolder.evalCLM_apply,BoundedHolder.mulHolder_apply,
    BoundedHolder.directionalCLM_apply,smul_eq_mul,partialDeriv,pow_two]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
