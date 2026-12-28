module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NariaiMetric
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.HorizontalRicci
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic

/-! # The actual Levi-Civita curvature of the unit Nariai product

Compute the symbols from the diagonal metric on the open chart and
apply the native all-block Ricci theorem. This verifies Ric=metric as
a bilinear tensor, not as an assumed equation on the reduced fields. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
local notation "Plane" => (ℝ×ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

private theorem Us:ContDiff ℝ ∞ U:=Real.contDiff_sin.comp contDiff_fst
private theorem Vs:ContDiff ℝ ∞ V:=Real.contDiff_sin.comp contDiff_snd

theorem Uder(i:OrbitSlot)(p:Plane):
    orbitD i U p=if i=0 then Real.cos p.1 else 0:=by
  have H:HasFDerivAt U (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p:=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold orbitD
  rw [H.fderiv]
  fin_cases i <;> simp [planarBasis]

theorem Vder(i:OrbitSlot)(p:Plane):
    orbitD i V p=if i=1 then Real.cos p.2 else 0:=by
  have H:HasFDerivAt V (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold orbitD
  rw [H.fderiv]
  fin_cases i <;> simp [planarBasis]

private theorem firstQ(p:Plane)(a:OrbitSlot):firstBlock Q p a=0:=by
  ext i j
  simp [firstBlock,Q_eq]

private theorem firstG(p:Plane)(a:OrbitSlot):firstBlock G p a=
    if a=0 then Matrix.diagonal ![0,-2*U p*Real.cos p.1]
    else Matrix.diagonal ![2*V p*Real.cos p.2,0] := by
  have Hu : orbitD a (fun z=>U z^2) p = 2*U p*orbitD a U p := by
    have H:=((Us.differentiable (by simp) p).hasFDerivAt).pow 2
    unfold orbitD
    rw [H.fderiv]
    simp
  have Hv : orbitD a (fun z=>V z^2) p = 2*V p*orbitD a V p := by
    have H:=((Vs.differentiable (by simp) p).hasFDerivAt).pow 2
    unfold orbitD
    rw [H.fderiv]
    simp
  have Hn : orbitD a (fun z=>-(U z)^2) p = -orbitD a (fun z=>U z^2) p := by
    have H:=(((Us.differentiable (by simp) p).hasFDerivAt).pow 2)
    unfold orbitD
    have N:HasFDerivAt (fun z=>-(U z)^2) _ p:=H.neg
    rw [N.fderiv,H.fderiv]
    simp
  ext i j
  change orbitD a (fun z=>G z i j) p=_
  simp_rw [G_eq]
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | rw [Hn,Hu,Uder]; fin_cases a <;> simp
    | rw [Hv,Vder]; fin_cases a <;> simp
    | unfold orbitD; simp; fin_cases a <;> simp
private theorem invG {p:Plane}(hp:p∈interior): (G p)⁻¹=Matrix.diagonal ![(V p^2)⁻¹, -(U p^2)⁻¹] :=by
  apply Matrix.inv_eq_left_inv
  rw [G_eq,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [(Upos hp).ne',(Vpos hp).ne']

private def C (p:Plane) : CircularSlot→CircularSlot→CircularSlot→ℝ
  | .inl a,.inr b,.inr c =>
      if a=0∧b=1∧c=1 then U p*Real.cos p.1
      else if a=1∧b=0∧c=0 then -V p*Real.cos p.2 else 0
  | .inr a,.inl b,.inr c | .inr a,.inr c,.inl b =>
      if a=1∧b=0∧c=1 then Real.cos p.1/U p
      else if a=0∧b=1∧c=0 then Real.cos p.2/V p else 0
  | _,_,_=>0

private theorem symbol_eq {p:Plane}(hp:p∈interior)(a i j:CircularSlot):
    orbitBlockChristoffel Q G p a i j=C p a i j:=by
  unfold orbitBlockChristoffel
  rw [show (Q p)⁻¹ = 1 by simp [Q_eq],invG hp,funext (firstQ p)]
  cases a <;> cases i <;> cases j <;> rename_i a i j <;>
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [C,blockSymbol,firstG,Matrix.diagonal_apply,Matrix.one_apply]
  all_goals field_simp [(Upos hp).ne',(Vpos hp).ne']


private theorem HcosDivSin (x:ℝ)(h:Real.sin x≠0):
    HasDerivAt (fun y=>Real.cos y/Real.sin y) (-1/Real.sin x^2) x:=by
  convert (Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) h using 1
  field_simp [h]
  nlinarith only [Real.sin_sq_add_cos_sq x]

private theorem HX (p:Plane) :
    HasFDerivAt (fun z=>U z*Real.cos z.1)
      ((Real.cos p.1^2-U p^2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p:=by
  have H:HasDerivAt (fun z=>Real.sin z*Real.cos z) (Real.cos p.1^2-U p^2) p.1:=by
    convert (Real.hasDerivAt_sin p.1).fun_mul (Real.hasDerivAt_cos p.1) using 1; simp [U]; ring
  exact H.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt

private theorem HY (p:Plane):
    HasFDerivAt (fun z=> -V z*Real.cos z.2)
      ((V p^2-Real.cos p.2^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=by
  have H:HasDerivAt (fun z=> -Real.sin z*Real.cos z) (V p^2-Real.cos p.2^2) p.2:=by
    convert (Real.hasDerivAt_sin p.2).neg.fun_mul (Real.hasDerivAt_cos p.2) using 1; simp [V]; ring
  exact H.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private theorem Hcx {p:Plane}(hp:p∈interior):
    HasFDerivAt (fun z=>Real.cos z.1/U z)
      ((-1/U p^2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p:=
  (HcosDivSin p.1 (Upos hp).ne').comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt

private theorem Hcy {p:Plane}(hp:p∈interior):
    HasFDerivAt (fun z=>Real.cos z.2/V z)
      ((-1/V p^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
  (HcosDivSin p.2 (Vpos hp).ne').comp_hasFDerivAt p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private theorem Cdiff {p:Plane}(hp:p∈interior)(a i j:CircularSlot):
    DifferentiableAt ℝ (fun z=>C z a i j) p:=by
  have KY:ContDiff ℝ ∞ (fun y:Plane=>Real.cos y.2):=Real.contDiff_cos.comp contDiff_snd
  have DY:DifferentiableAt ℝ (fun y=>V y*Real.cos y.2) p:=
    (Vs.differentiable (by simp) p).mul (KY.differentiable (by simp) p)
  cases a <;> cases i <;> cases j <;> rename_i a i j <;>
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [C]
  all_goals first

    | exact (HX p).differentiableAt

    | exact DY
    | exact (Hcx hp).differentiableAt
    | exact (Hcy hp).differentiableAt

theorem symbol_diff {p:Plane}(hp:p∈interior)(a i j:CircularSlot):
    DifferentiableAt ℝ (fun z=>orbitBlockChristoffel Q G z a i j) p :=
  (Cdiff hp a i j).congr_of_eventuallyEq
    (Filter.Eventually.mono (show ∀ᶠ z in 𝓝 p, z∈interior from interior_open.mem_nhds hp)
      fun _z hz=>symbol_eq hz a i j)

private def Cder (p:Plane) (r:OrbitSlot) : CircularSlot→CircularSlot→CircularSlot→ℝ
  | .inl a,.inr b,.inr c =>
      if r=0∧a=0∧b=1∧c=1 then Real.cos p.1^2-U p^2
      else if r=1∧a=1∧b=0∧c=0 then V p^2-Real.cos p.2^2 else 0
  | .inr a,.inl b,.inr c | .inr a,.inr c,.inl b =>
      if r=0∧a=1∧b=0∧c=1 then -1/U p^2
      else if r=1∧a=0∧b=1∧c=0 then -1/V p^2 else 0
  | _,_,_=>0

private theorem Cder_eq {p:Plane}(hp:p∈interior)(r:OrbitSlot)(a i j:CircularSlot):
    orbitD r (fun z=>C z a i j) p=Cder p r a i j:=by
  have Ex:orbitD r (fun z=>U z*Real.cos z.1) p=
      (if r=0 then Real.cos p.1^2-U p^2 else 0):=by
    unfold orbitD
    rw [(HX p).fderiv]
    fin_cases r <;> simp [planarBasis]
  have Ey:orbitD r (fun z=> -V z*Real.cos z.2) p=
      (if r=1 then V p^2-Real.cos p.2^2 else 0):=by
    unfold orbitD
    rw [(HY p).fderiv]
    fin_cases r <;> simp [planarBasis]
  have Ecx:orbitD r (fun z=>Real.cos z.1/U z) p=
      (if r=0 then -1/U p^2 else 0):=by
    unfold orbitD
    rw [(Hcx hp).fderiv]
    fin_cases r <;> simp [planarBasis]
  have Ecy:orbitD r (fun z=>Real.cos z.2/V z) p=
      (if r=1 then -1/V p^2 else 0):=by
    unfold orbitD
    rw [(Hcy hp).fderiv]
    fin_cases r <;> simp [planarBasis]
  cases a <;> cases i <;> cases j <;> rename_i a i j <;>
    fin_cases r <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [C,Cder]
  all_goals first
    | (simp [orbitD]; done)
    | simpa [orbitD] using Ex
    | simpa [orbitD] using Ey
    | simpa [orbitD] using Ecx
    | simpa [orbitD] using Ecy


private theorem slot_deriv {p:Plane}(hp:p∈interior)(r a i j:CircularSlot):
    orbitSlotDerivative r (fun z=>orbitBlockChristoffel Q G z a i j) p =
      match r with | .inl r=>Cder p r a i j | .inr _=>0 :=by
  cases r with
  | inr r=>rfl
  | inl r=>
    change orbitD r (fun z=>orbitBlockChristoffel Q G z a i j) p=_
    have E:(fun z=>orbitBlockChristoffel Q G z a i j)=ᶠ[𝓝 p] fun z=>C z a i j:=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝 p, z∈interior from interior_open.mem_nhds hp) fun z hz=>symbol_eq hz a i j
    unfold orbitD
    rw [E.fderiv_eq]
    exact Cder_eq hp r a i j

set_option maxHeartbeats 1200000 in
theorem ricci_symbol {p:Plane}(hp:p∈interior)(i j:CircularSlot):
    let B:=orbitBlockChristoffel Q G
    (∑ a, (orbitSlotDerivative a (fun z=>B z a i j) p-
      orbitSlotDerivative i (fun z=>B z a a j) p+
      ∑ b,(B p b i j*B p a a b-B p b a j*B p a i b))) =
      Matrix.fromBlocks (Q p) 0 0 (G p) i j:=by
  dsimp only
  simp_rw [slot_deriv hp,symbol_eq hp]
  rw [Q_eq,G_eq]
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_sum_type,Fin.sum_univ_two,C,Cder,Matrix.fromBlocks]
  all_goals
    field_simp [(Upos hp).ne',(Vpos hp).ne']
  all_goals
    dsimp only [U,V]
    nlinarith only [Real.sin_sq_add_cos_sq p.1,Real.sin_sq_add_cos_sq p.2]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
