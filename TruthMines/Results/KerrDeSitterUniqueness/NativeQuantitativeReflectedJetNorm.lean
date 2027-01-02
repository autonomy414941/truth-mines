/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartCompactExtraction
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
import Mathlib.Tactic

/-! Quantitative reflected periodic promotion and the true mean-zero
value estimate. Only actual derivative bounds on the principal
rectangle enter; no modulus bound is asserted here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function MeasureTheory Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

private def orbitSignX:OrbitPlane≃ₗᵢ[ℝ]OrbitPlane where
  toLinearEquiv:=LinearEquiv.prodCongr (LinearEquiv.neg ℝ) (LinearEquiv.refl ℝ ℝ)
  norm_map':=by intro p;simp [Prod.norm_def]

private def orbitSignY:OrbitPlane≃ₗᵢ[ℝ]OrbitPlane where
  toLinearEquiv:=LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)
  norm_map':=by intro p;simp [Prod.norm_def]

private theorem orbitAffine_jet_norm (e:OrbitPlane≃ₗᵢ[ℝ]OrbitPlane)
    (t:OrbitPlane)(f:OrbitPlane→ℝ)(k:ℕ)(z:OrbitPlane):
    ‖iteratedFDeriv ℝ k (fun w=>f (e w+t)) z‖=
      ‖iteratedFDeriv ℝ k f (e z+t)‖:=by
  calc
    _=‖iteratedFDeriv ℝ k (fun w=>f (w+t)) (e z)‖:=
      e.norm_iteratedFDeriv_comp_right (fun w=>f (w+t)) z k
    _=_:=by rw [iteratedFDeriv_comp_add_right]

private theorem reflected_jet_norm_x {f:OrbitPlane→ℝ}(fr:IsReflectedEven2D f)(k:ℕ)(x y:ℝ):
    ‖iteratedFDeriv ℝ k f (2*Real.pi-x,y)‖=‖iteratedFDeriv ℝ k f (x,y)‖:=by
  have E:(fun w:OrbitPlane=>f (orbitSignX w+(2*Real.pi,0)))=f:=by
    funext w
    have h:orbitSignX w+(2*Real.pi,0)=(2*Real.pi-w.1,w.2):=by
      change (-w.1+2*Real.pi,w.2+0)=(2*Real.pi-w.1,w.2)
      congr 1 <;> ring
    rw [h]
    exact (fr w.1 w.2).2.1
  have H:=orbitAffine_jet_norm orbitSignX (2*Real.pi,0) f k (x,y)
  rw [E] at H
  have e:orbitSignX (x,y)+(2*Real.pi,0)=(2*Real.pi-x,y):=by
    change (-x+2*Real.pi,y+0)=(2*Real.pi-x,y)
    congr 1 <;> ring
  rw [e] at H
  exact H.symm

private theorem reflected_jet_norm_y {f:OrbitPlane→ℝ}(fr:IsReflectedEven2D f)(k:ℕ)(x y:ℝ):
    ‖iteratedFDeriv ℝ k f (x,2*Real.pi-y)‖=‖iteratedFDeriv ℝ k f (x,y)‖:=by
  have E:(fun w:OrbitPlane=>f (orbitSignY w+(0,2*Real.pi)))=f:=by
    funext w
    have h:orbitSignY w+(0,2*Real.pi)=(w.1,2*Real.pi-w.2):=by
      change (w.1+0,-w.2+2*Real.pi)=(w.1,2*Real.pi-w.2)
      congr 1 <;> ring
    rw [h]
    exact (fr w.1 w.2).2.2.2
  have H:=orbitAffine_jet_norm orbitSignY (0,2*Real.pi) f k (x,y)
  rw [E] at H
  have e:orbitSignY (x,y)+(0,2*Real.pi)=(x,2*Real.pi-y):=by
    change (x+0,-y+2*Real.pi)=(x,2*Real.pi-y)
    congr 1 <;> ring
  rw [e] at H
  exact H.symm

/-- The actual jet bound on the closed principal rectangle extends
to the whole periodic plane with no change in the constant. -/
theorem reflected_jet_bound_of_principal {f:OrbitPlane→ℝ}(fr:IsReflectedEven2D f)
    (k:ℕ){C:ℝ}(h:∀p∈closedOrbitRect2,‖iteratedFDeriv ℝ k f p‖≤C):
    ∀p:OrbitPlane,‖iteratedFDeriv ℝ k f p‖≤C:=by
  intro p
  let P:=2*Real.pi
  have hP:0<P:=by dsimp[P];positivity
  let a:=⌊p.1/P⌋
  let b:=⌊p.2/P⌋
  let q:OrbitPlane:=(p.1-a*P,p.2-b*P)
  have hq:q∈Icc 0 P×ˢIcc 0 P:=⟨⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩,
    ⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩⟩
  have e:iteratedFDeriv ℝ k f p=iteratedFDeriv ℝ k f q:=by
    calc
      _=iteratedFDeriv ℝ k f (p.1-a*P,p.2):=
        ((reflected_jet_period_x fr k p.2).sub_int_mul_eq a).symm
      _=_:=((reflected_jet_period_y fr k (p.1-a*P)).sub_int_mul_eq b).symm
  rw [e]
  let x:=if q.1≤Real.pi then q.1 else 2*Real.pi-q.1
  let y:=if q.2≤Real.pi then q.2 else 2*Real.pi-q.2
  have hx:x∈Icc 0 Real.pi:=by
    dsimp [x]
    split_ifs with A
    · exact ⟨hq.1.1,A⟩
    · dsimp [P] at hq
      exact ⟨by linarith only [hq.1.2],by linarith only [A]⟩
  have hy:y∈Icc 0 Real.pi:=by
    dsimp [y]
    split_ifs with A
    · exact ⟨hq.2.1,A⟩
    · dsimp [P] at hq
      exact ⟨by linarith only [hq.2.2],by linarith only [A]⟩
  have ex:‖iteratedFDeriv ℝ k f q‖=‖iteratedFDeriv ℝ k f (x,q.2)‖:=by
    dsimp [x]
    split_ifs with A
    · rfl
    · exact (reflected_jet_norm_x fr k q.1 q.2).symm
  have ey:‖iteratedFDeriv ℝ k f (x,q.2)‖=‖iteratedFDeriv ℝ k f (x,y)‖:=by
    dsimp [y]
    split_ifs with A
    · rfl
    · exact (reflected_jet_norm_y fr k x q.2).symm
  rw [ex,ey]
  exact h (x,y) ⟨hx,hy⟩

theorem reflectedHolder_norm_le_of_principal_jet_caps (m:ℕ){α:ℝ≥0}(hα:α≤1)
    {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fr:IsReflectedEven2D f)(C:ℝ≥0)
    (h:∀k≤m+1,∀p∈closedOrbitRect2,‖iteratedFDeriv ℝ k f p‖≤C):
    ‖reflectedHolder m hα fs fr‖≤(2:ℝ)*C:=by
  let U:=reflectedHolder m hα fs fr
  have hf:ContDiff ℝ (m+1:ℕ) f:=fs.of_le (by simp)
  have hb(k:ℕ)(hk:k≤m+1)(p:OrbitPlane):‖iteratedFDeriv ℝ k f p‖≤C:=
    reflected_jet_bound_of_principal fr k (h k hk) p
  change ‖U.val‖≤(2:ℝ)*C
  apply (BoundedHolder.norm_le_iff U.val (2*C)).2
  constructor
  · intro k hk p
    change ‖iteratedFDeriv ℝ k f p‖≤_
    exact (hb k (by omega) p).trans (by push_cast;linarith [C.coe_nonneg])
  · change HolderWith (2*C) α (iteratedFDeriv ℝ m f)
    apply BoundedHolder.holderWith_of_lipschitz_bounded _ (hb m (Nat.le_succ m)) hα
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m))
    intro p
    rw [←NNReal.coe_le_coe,coe_nnnorm,fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact hb (m+1) le_rfl p

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

/-- Uniform absolute value from an actual mean-zero logarithm and its
first derivative bound on the compact convex native rectangle. -/
theorem rectangle_mean_zero_value_bound {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    {B:ℝ}(hB:0≤B)(hmean:(∫p in closedOrbitRect2,f p)=0)
    (hD:∀p∈closedOrbitRect2,‖fderiv ℝ f p‖≤B) :
    ∀p∈closedOrbitRect2,|f p|≤B*Real.pi:=by
  intro p hp
  have hK:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have hcv:Convex ℝ closedOrbitRect2:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hfI:IntegrableOn f closedOrbitRect2 volume:=fs.continuous.continuousOn.integrableOn_compact hK
  have hcI(t:ℝ):IntegrableOn (fun _:OrbitPlane=>t) closedOrbitRect2 volume:=
    continuous_const.continuousOn.integrableOn_compact hK
  have H(q:OrbitPlane)(hq:q∈closedOrbitRect2):|f p-f q|≤B*Real.pi:=by
    have E:|f p-f q|≤B*‖p-q‖:=by
      simpa only [Real.norm_eq_abs] using hcv.norm_image_sub_le_of_norm_fderiv_le
        (fun x _=>(fs.differentiable (by simp) x)) hD hq hp
    have Hpq:‖p-q‖≤Real.pi:=by
      change max |p.1-q.1| |p.2-q.2|≤Real.pi
      exact max_le (abs_le.mpr ⟨by linarith only [hp.1.1,hq.1.2],by linarith only [hp.1.2,hq.1.1]⟩)
        (abs_le.mpr ⟨by linarith only [hp.2.1,hq.2.2],by linarith only [hp.2.2,hq.2.1]⟩)
    exact E.trans (mul_le_mul_of_nonneg_left Hpq hB)
  have L:=setIntegral_mono_on (hcI (f p-B*Real.pi)) hfI hK.measurableSet
    (fun q hq=>by have E:=(abs_le.mp (H q hq)).2;linarith)
  have U:=setIntegral_mono_on hfI (hcI (f p+B*Real.pi)) hK.measurableSet
    (fun q hq=>by have E:=(abs_le.mp (H q hq)).1;linarith)
  rw [Transition.rectangleIntegral_const,hmean] at L
  rw [Transition.rectangleIntegral_const,hmean] at U
  have hpπ:0<Real.pi^2:=by positivity
  refine abs_le.mpr ⟨?_,?_⟩
  · by_contra! e
    have h:Real.pi^2*(f p+B*Real.pi)<0:=mul_neg_of_pos_of_neg hpπ (by linarith only [e])
    linarith only [U,h]
  · by_contra! e
    have h:0<Real.pi^2*(f p-B*Real.pi):=mul_pos hpπ (by linarith only [e])
    linarith only [L,h]

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
