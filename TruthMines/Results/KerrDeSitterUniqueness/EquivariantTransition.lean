module

public import TruthMines.Results.KerrDeSitterUniqueness.PhysicalBlockJets
import Mathlib.Tactic

/-! # Composition of the genuine frozen coordinate isometries
Two maps to the same exterior induce an equivariant isometry of
their conformal orbit rectangles, without assuming boundary values. -/

@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition

abbrev D := exteriorRectDomain4
abbrev Between (S T:Space) := IsEquivariantlyIsometricTo4 S D T.metric4

theorem open_D : IsOpen D :=
  ((isOpen_Ioo.preimage (continuous_apply 2)).inter (isOpen_Ioo.preimage (continuous_apply 3)))

theorem axial_mem (q:Vec4)(h:q∈D)(θ:ℝ):axialShift4 θ q∈D:=h
theorem time_mem (q:Vec4)(h:q∈D)(τ:ℝ):timeShift4 τ q∈D:=h

private theorem basis_sum (v:Vec4): (∑ i:Fin 4,v i • basisVec4 i)=v:=by
  ext i
  simp [basisVec4,Finset.sum_apply]

private theorem jac_comp {F G:Vec4→Vec4}{q:Vec4}
    (hf:DifferentiableAt ℝ F q)(hg:DifferentiableAt ℝ G (F q)):
    jacobianMat4 (G∘F) q=jacobianMat4 G (F q)*jacobianMat4 F q:=by
  ext i j
  let pr:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i
  have dG:DifferentiableAt ℝ (fun z=>G z i) (F q):=pr.differentiableAt.comp (F q) hg
  change fderiv ℝ ((fun z=>G z i)∘F) q (basisVec4 j)=_
  rw [fderiv_comp q dG hf,ContinuousLinearMap.comp_apply,
    ←basis_sum (fderiv ℝ F q (basisVec4 j)),map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have h:(fderiv ℝ F q (basisVec4 j)) k=jacobianMat4 F q k j:=by
    let pk:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) k
    have e:HasFDerivAt (fun z=>F z k) (pk.comp (fderiv ℝ F q)) q:=
      pk.hasFDerivAt.comp q hf.hasFDerivAt
    change _=fderiv ℝ (fun z=>F z k) q (basisVec4 j)
    rw [e.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [map_smul,h,smul_eq_mul]
  change _=fderiv ℝ (fun z=>G z i) (F q) (basisVec4 k)*_
  ring

variable {S T:Space}{Ω:Set Vec4}{g:Sym2Field4}
variable (A:IsEquivariantlyIsometricTo4 S Ω g)(B:IsEquivariantlyIsometricTo4 T Ω g)

def map :Vec4→Vec4:=B.Υ_inv∘A.Υ

theorem map_maps:MapsTo (map A B) D D:=B.Υ_inv_maps.comp A.Υ_maps

theorem map_smooth:ContDiffOn ℝ ∞ (map A B) D:=by
  exact (contDiffOn_pi.mpr B.Υ_inv_smooth).comp (contDiffOn_pi.mpr A.Υ_smooth) A.Υ_maps

theorem map_target (q:Vec4)(h:q∈D):B.Υ (map A B q)=A.Υ q:=
  B.Υ_right_inv _ (A.Υ_maps h)

theorem map_inverse (q:Vec4)(h:q∈D):map B A (map A B q)=q:=by
  change A.Υ_inv (B.Υ (map A B q))=q
  rw [map_target A B q h,A.Υ_left_inv q h]

theorem target_inj:InjOn B.Υ D:=by
  intro q hq r hr e
  rw [←B.Υ_left_inv q hq,←B.Υ_left_inv r hr,e]

theorem map_axial (q:Vec4)(h:q∈D)(θ:ℝ):
    map A B (axialShift4 θ q)=axialShift4 θ (map A B q):=by
  apply target_inj B (map_maps A B (axial_mem q h θ))
    (axial_mem _ (map_maps A B h) θ)
  rw [map_target A B _ (axial_mem q h θ),
    B.axial_equivariant θ _ (map_maps A B h),map_target A B q h,
    A.axial_equivariant θ q h]

def scale:ℝ:=A.s/B.s
def shift:ℝ:=A.B-B.B*scale A B

theorem map_time (q:Vec4)(h:q∈D)(τ:ℝ):
    map A B (timeShift4 τ q)=
      timeShift4 (scale A B*τ) (axialShift4 (-(shift A B*τ)) (map A B q)):=by
  have hm:=map_maps A B h
  have ha:=axial_mem _ hm (-(shift A B*τ))
  apply target_inj B (map_maps A B (time_mem q h τ)) (time_mem _ ha _)
  rw [map_target A B _ (time_mem q h τ),
    B.stationary_equivariant _ _ ha,B.axial_equivariant _ _ hm,map_target A B q h,
    A.stationary_equivariant τ q h]
  ext i
  fin_cases i <;> simp [timeShift4,axialShift4,shift,scale] <;>
    field_simp [B.s_pos.ne'] <;> ring

theorem metric (q:Vec4)(h:q∈D):
    pullbackSym2_4 (map A B) T.metric4 q=S.metric4 q:=by
  have ev:B.Υ∘map A B =ᶠ[𝓝 q] A.Υ:=by
    filter_upwards [open_D.mem_nhds h] with z hz
    exact map_target A B z hz
  have j:jacobianMat4 (B.Υ∘map A B) q=jacobianMat4 A.Υ q:=by
    ext i k
    exact congrArg (fun L:Vec4→L[ℝ]ℝ=>L (basisVec4 k)) ((ev.fun_comp (fun v:Vec4=>v i)).fderiv_eq)
  have df:DifferentiableAt ℝ (map A B) q:=
    ((map_smooth A B).contDiffAt (open_D.mem_nhds h)).differentiableAt (by simp)
  have dg:DifferentiableAt ℝ B.Υ (map A B q):=
    ((contDiffOn_pi.mpr B.Υ_smooth).contDiffAt (open_D.mem_nhds (map_maps A B h))).differentiableAt (by simp)
  have eq:jacobianMat4 A.Υ q=jacobianMat4 B.Υ (map A B q)*jacobianMat4 (map A B) q:=
    j.symm.trans (jac_comp df dg)
  rw [←A.metric_pullback_eq q h]
  unfold pullbackSym2_4
  rw [←B.metric_pullback_eq _ (map_maps A B h)]
  unfold pullbackSym2_4
  rw [eq,Matrix.transpose_mul,map_target A B q h]
  simp only [Matrix.mul_assoc]

/-- Transition between any two actual coordinate isometries to the
same target. The time scale remains positive. -/
def between :Between S T where
  s:=scale A B
  B:=shift A B
  s_pos:=div_pos A.s_pos B.s_pos
  Υ:=map A B
  Υ_inv:=map B A
  Υ_smooth:=contDiffOn_pi.mp (map_smooth A B)
  Υ_inv_smooth:=contDiffOn_pi.mp (map_smooth B A)
  Υ_maps:=map_maps A B
  Υ_inv_maps:=map_maps B A
  Υ_left_inv:=map_inverse A B
  Υ_right_inv:=map_inverse B A
  axial_equivariant:=fun θ q h=>map_axial A B q h θ
  stationary_equivariant:=fun τ q h=>map_time A B q h τ
  metric_pullback_eq:=metric A B

end TruthMines.Results.KerrDeSitterUniqueness.Transition
