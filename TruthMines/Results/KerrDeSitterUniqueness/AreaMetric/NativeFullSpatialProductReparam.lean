/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! # Actual spatial product-time reparametrization

A genuine inverse time with its derivative rescales the actual
normal velocity. The same literal spatial map then has the
separated metric and lapse coefficients at every admitted principal
point. Positive diagonal coefficients imply nonsingularity of the
actual ambient derivative. No global injectivity or covering
property of the map is asserted. -/

@[expose] public noncomputable section
open Set Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)

private theorem positive_orthogonal_derivative_bijective {σ:Plane→ℝ}{Φ:Plane→Plane}{w:Plane}
    (hd:DifferentiableAt ℝ Φ w)
    (h00:0<conformalAreaPair 1 σ (Φ w) (planeD 0 Φ w) (planeD 0 Φ w))
    (h01:conformalAreaPair 1 σ (Φ w) (planeD 0 Φ w) (planeD 1 Φ w)=0)
    (h10:conformalAreaPair 1 σ (Φ w) (planeD 1 Φ w) (planeD 0 Φ w)=0)
    (h11:0<conformalAreaPair 1 σ (Φ w) (planeD 1 Φ w) (planeD 1 Φ w)):
    Function.Bijective (fderiv ℝ Φ w) := by
  let L:=fderiv ℝ Φ w
  let u:=planeD 0 Φ w
  let v:=planeD 1 Φ w
  let Q:=conformalAreaPair 1 σ (Φ w)
  have de(k:Plane):L k=k.1•u+k.2•v:=by
    conv_lhs=>rw [show k=k.1•planarBasis 0+k.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul,←planeD_eq_fderiv 0 hd,←planeD_eq_fderiv 1 hd]
  have p00:0<Q u u:=h00
  have p01:Q u v=0:=h01
  have p10:Q v u=0:=h10
  have p11:0<Q v v:=h11
  have inj:Function.Injective L:=by
    apply (injective_iff_map_eq_zero L).mpr
    intro k hk
    have A:Q u (L k)=0:=by rw [hk,map_zero]
    have B:Q v (L k)=0:=by rw [hk,map_zero]
    rw [de k,map_add,map_smul,map_smul,p01] at A
    simp only [smul_eq_mul,mul_zero,add_zero] at A
    rw [de k,map_add,map_smul,map_smul,p10] at B
    simp only [smul_eq_mul,mul_zero,zero_add] at B
    exact Prod.ext ((mul_eq_zero.mp A).resolve_right p00.ne')
      ((mul_eq_zero.mp B).resolve_right p11.ne')
  have surj:Function.Surjective L:=LinearMap.injective_iff_surjective.mp inj
  exact ⟨inj,surj⟩

/-- The actual full spatial parametrization on the new real
longitudinal time. The good original interval, the true individual
coefficients, the positive separated lapse and the inverse derivative
are maintained as explicit input. The equalities concern the literal
map composed with that supplied time coordinate. -/
theorem infinite_optical_full_spatial_reparam {I:Set ℝ}(Io:IsOpen I)(h0:(0:ℝ)∈I)
    (σ U V Y:Plane→ℝ)(φ:Plane→Plane)
    (hφ:ContDiffOn ℝ ∞ φ (Ioo (0:ℝ) 1×ˢ I))
    (α f τ:ℝ→ℝ)(hα:∀s∈Ioo (0:ℝ) 1,0<α s)(hf:∀t∈I,0<f t)
    (hτ:ContDiff ℝ ∞ τ)(hτI:MapsTo τ univ I)
    (hτD:∀x:ℝ,HasDerivAt τ (f (τ x))⁻¹ x)
    (hprod:∀z∈Ioo (0:ℝ) 1×ˢ I,
      let G:=fun p i j=>conformalAreaPair 1 σ (φ p) (planeD i φ p) (planeD j φ p)
      0<G z 0 0∧G z 0 0=G (z.1,0) 0 0∧G z 0 1=0∧G z 1 0=0∧
      G z 1 1=(U (φ z))^2∧
      U (φ z)=α z.1*f z.2∧V (φ z)=V (φ (z.1,0))∧Y (φ z)=Y (φ (z.1,0))):
    let Φ:=fun w:Plane=>φ (w.1,τ w.2)
    let u:=f∘τ
    ContDiffOn ℝ ∞ Φ (Ioo (0:ℝ) 1×ˢ (univ:Set ℝ))∧
    ∀w∈Ioo (0:ℝ) 1×ˢ (univ:Set ℝ),
      let G₀:=conformalAreaPair 1 σ (φ (w.1,0)) (planeD 0 φ (w.1,0)) (planeD 0 φ (w.1,0))
      let H:=fun i j=>conformalAreaPair 1 σ (Φ w) (planeD i Φ w) (planeD j Φ w)
      0<G₀∧H 0 0=G₀∧H 0 1=0∧H 1 0=0∧H 1 1=(α w.1)^2∧
      U (Φ w)=α w.1*u w.2∧V (Φ w)=V (φ (w.1,0))∧Y (Φ w)=Y (φ (w.1,0))∧
      Function.Bijective (fderiv ℝ Φ w) := by
  dsimp only
  let Ψ:=fun w:Plane=>(w.1,τ w.2)
  let Φ:=fun w:Plane=>φ (Ψ w)
  let D:=Ioo (0:ℝ) 1×ˢ (univ:Set ℝ)
  let E:=Ioo (0:ℝ) 1×ˢ I
  have Ψs:ContDiff ℝ ∞ Ψ:=contDiff_fst.prodMk (hτ.comp contDiff_snd)
  have Ψm:MapsTo Ψ D E:=fun w hw=>⟨hw.1,hτI (mem_univ _)⟩
  have Φs:ContDiffOn ℝ ∞ Φ D:=hφ.comp Ψs.contDiffOn Ψm
  refine ⟨Φs,?_⟩
  intro w hw
  let z:=Ψ w
  let d:=f (τ w.2)
  have hz:z∈E:=Ψm hw
  have d0:0<d:=hf _ hz.2
  have α0:=hα w.1 hw.1
  have regφ:ContDiffAt ℝ ∞ φ z:=hφ.contDiffAt ((isOpen_Ioo.prod Io).mem_nhds hz)
  have regΦ:ContDiffAt ℝ ∞ Φ w:=regφ.comp w Ψs.contDiffAt
  have ds:planeD 0 Φ w=planeD 0 φ z:=by
    have H:=planeD_space_section (regφ.differentiableAt (by simp))
    have H':HasDerivAt (fun r=>Φ (r,w.2)) (planeD 0 φ z) w.1:=H
    exact (planeD_space_section (regΦ.differentiableAt (by simp))).unique H'
  have dt:planeD 1 Φ w=d⁻¹•planeD 1 φ z:=by
    have H:=planeD_time_section (regφ.differentiableAt (by simp))
    have H':HasDerivAt (fun r=>Φ (w.1,r)) (d⁻¹•planeD 1 φ z) w.2:=
      H.scomp w.2 (hτD w.2)
    exact (planeD_time_section (regΦ.differentiableAt (by simp))).unique H'
  let G:=fun p i j=>conformalAreaPair 1 σ (φ p) (planeD i φ p) (planeD j φ p)
  let H:=fun i j=>conformalAreaPair 1 σ (Φ w) (planeD i Φ w) (planeD j Φ w)
  let G₀:=G (w.1,0) 0 0
  obtain ⟨_,g00,g01,g10,g11,hU,hV,hY⟩:=hprod z hz
  have Gpos:0<G₀:=(hprod (w.1,0) ⟨hw.1,h0⟩).1
  have h00:H 0 0=G₀:=by
    change conformalAreaPair 1 σ (Φ w) (planeD 0 Φ w) (planeD 0 Φ w)=G₀
    rw [ds]
    exact g00
  have h01:H 0 1=0:=by
    change conformalAreaPair 1 σ (Φ w) (planeD 0 Φ w) (planeD 1 Φ w)=0
    rw [ds,dt,map_smul]
    change d⁻¹*G z 0 1=0
    rw [show G z 0 1=0 from g01,mul_zero]
  have h10:H 1 0=0:=by
    change conformalAreaPair 1 σ (Φ w) (planeD 1 Φ w) (planeD 0 Φ w)=0
    rw [ds,dt,map_smul,smul_apply]
    change d⁻¹*G z 1 0=0
    rw [show G z 1 0=0 from g10,mul_zero]
  have h11:H 1 1=(α w.1)^2:=by
    change conformalAreaPair 1 σ (Φ w) (planeD 1 Φ w) (planeD 1 Φ w)=(α w.1)^2
    rw [dt]
    simp only [map_smul,smul_apply,smul_eq_mul]
    change d⁻¹*(d⁻¹*G z 1 1)=(α w.1)^2
    rw [show G z 1 1=(U (φ z))^2 from g11,hU]
    change d⁻¹*(d⁻¹*(α w.1*d)^2)=(α w.1)^2
    field_simp [d0.ne']
  have H00:0<H 0 0:=h00.symm ▸ Gpos
  have H11:0<H 1 1:=h11.symm ▸ sq_pos_of_pos α0
  have bij:=positive_orthogonal_derivative_bijective (regΦ.differentiableAt (by simp)) H00 h01 h10 H11
  exact ⟨Gpos,h00,h01,h10,h11,hU,hV,hY,bij⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
