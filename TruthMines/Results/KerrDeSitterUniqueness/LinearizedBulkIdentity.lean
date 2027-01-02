/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
import Mathlib.Tactic

/-! # Pointwise linearized Routhian bulk square

The physical conformal directional derivatives retain the modulus.
The target coordinates are `p,Y` with metric
`dp² + exp(-4p) dY² / 4`; the components of the variation are
`P,Z`, with `Z=δY/(2 exp(2p))`. The equation below is the local
divergence identity before the horizon and polar boundary terms are
integrated. All derivatives are derivatives of the underlying fields. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def d (μ:ℝ) (i:Fin 2) (f:OrbitPlane→ℝ) : OrbitPlane→ℝ :=
  directional (if i=0 then (μ⁻¹,0) else (0,1)) f

def divergence (μ:ℝ) (F:Fin 2→OrbitPlane→ℝ) (z:OrbitPlane) : ℝ :=
  ∑i,d μ i (F i) z

def laplacian (μ:ℝ) (f:OrbitPlane→ℝ) : OrbitPlane→ℝ :=
  divergence μ (fun i=>d μ i f)

structure Fields where
  ρ : OrbitPlane→ℝ
  p : OrbitPlane→ℝ
  Y : OrbitPlane→ℝ
  Λpot : OrbitPlane→ℝ
  P : OrbitPlane→ℝ
  Z : OrbitPlane→ℝ
  s : OrbitPlane→ℝ
  v : OrbitPlane→ℝ

variable (μ:ℝ) (F:Fields)

def B (i:Fin 2) (z:OrbitPlane) := d μ i F.Y z/(2*Real.exp (2*F.p z))
def C1 (i:Fin 2) (z:OrbitPlane) := d μ i F.P z+2*B μ F i z*F.Z z
def C2 (i:Fin 2) (z:OrbitPlane) := d μ i F.Z z-2*B μ F i z*F.P z
def T (i:Fin 2) (z:OrbitPlane) := d μ i F.p z*F.P z+B μ F i z*F.Z z
def W (i:Fin 2) (z:OrbitPlane) := F.P z*B μ F i z-F.Z z*d μ i F.p z
def R (i:Fin 2) (z:OrbitPlane) := d μ i F.v z-F.v z/F.ρ z*d μ i F.ρ z

def flux1 (i:Fin 2) (z:OrbitPlane) :=
  F.P z*(F.ρ z*C1 μ F i z)+F.Z z*(F.ρ z*C2 μ F i z)

def flux2 (i:Fin 2) (z:OrbitPlane) := F.v z*T μ F i z

def flux3 (i:Fin 2) (z:OrbitPlane) :=
  (1/2:ℝ)*(F.v z*d μ i F.s z-F.s z*d μ i F.v z)

def bulkFlux (i:Fin 2) (z:OrbitPlane) :=
  flux1 μ F i z+flux2 μ F i z+flux3 μ F i z

def energyDensity (z:OrbitPlane) :=
  F.ρ z*((∑i,((C1 μ F i z)^2+(C2 μ F i z)^2+4*(W μ F i z)^2))+
    2*F.Λpot z*((F.P z-F.s z)^2+(F.Z z)^2))

/-- The exact component system of the covariant target linearization.
The `-4` target curvature and the differentiated cosmological force
are written with their actual signs. The two scalar constraints are
the linearized area-radius equation and the target first-law flux. -/
def EquationsAt (z:OrbitPlane) : Prop :=
  (∑i,(d μ i (fun q=>F.ρ q*C1 μ F i q) z+
      2*B μ F i z*(F.ρ z*C2 μ F i z)-4*F.ρ z*B μ F i z*W μ F i z)) =
      -2*F.Λpot z*F.ρ z*(F.s z-F.P z) -
        ∑i,R μ F i z*d μ i F.p z
  ∧ (∑i,(d μ i (fun q=>F.ρ q*C2 μ F i q) z-
      2*B μ F i z*(F.ρ z*C1 μ F i z)+4*F.ρ z*d μ i F.p z*W μ F i z)) =
      2*F.Λpot z*F.ρ z*F.Z z -
        ∑i,R μ F i z*B μ F i z
  ∧ divergence μ (fun i q=>F.ρ q*T μ F i q) z =
      -(F.ρ z/2)*(laplacian μ F.s z+2*F.Λpot z*F.s z)
  ∧ laplacian μ F.v z+2*F.Λpot z*F.v z =
      -4*F.Λpot z*F.ρ z*(F.s z-F.P z)

theorem energy_nonneg {z:OrbitPlane} (hρ:0≤F.ρ z) (hΛpot:0≤F.Λpot z) :
    0≤energyDensity μ F z:=by
  unfold energyDensity
  exact mul_nonneg hρ (add_nonneg (Finset.sum_nonneg (fun _ _=>by positivity))
    (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))))

private theorem d_mul (i:Fin 2) {f g:OrbitPlane→ℝ} {z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
    d μ i (fun q=>f q*g q) z=d μ i f z*g z+f z*d μ i g z :=
  directional_mul_real _ hf hg

private theorem d_add (i:Fin 2) {f g:OrbitPlane→ℝ} {z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
    d μ i (fun q=>f q+g q) z=d μ i f z+d μ i g z :=
  directional_add_real _ hf hg

private theorem d_sub (i:Fin 2) {f g:OrbitPlane→ℝ} {z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
    d μ i (fun q=>f q-g q) z=d μ i f z-d μ i g z :=
  directional_sub_real _ hf hg

private theorem d_const_mul (i:Fin 2) (c:ℝ) {f:OrbitPlane→ℝ} {z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z) :
    d μ i (fun q=>c*f q) z=c*d μ i f z:=by
  rw [d_mul μ i (differentiableAt_const c) hf]
  simp [d,directional_const]

private theorem d_dd (i:Fin 2) {f:OrbitPlane→ℝ} {z:OrbitPlane} (hf:ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (d μ i f) z :=
  (directional_contDiffAt (n:=1) _ hf).differentiableAt (by decide)

theorem bulk_divergence_identity {z:OrbitPlane}
    (hρ:0<F.ρ z)
    (ρ2:ContDiffAt ℝ 2 F.ρ z) (p2:ContDiffAt ℝ 2 F.p z)
    (Y2:ContDiffAt ℝ 2 F.Y z) (P2:ContDiffAt ℝ 2 F.P z)
    (Z2:ContDiffAt ℝ 2 F.Z z) (s2:ContDiffAt ℝ 2 F.s z)
    (v2:ContDiffAt ℝ 2 F.v z) (he:EquationsAt μ F z) :
    divergence μ (bulkFlux μ F) z=energyDensity μ F z:=by
  have ρd:=ρ2.differentiableAt (by decide)
  have pd:=p2.differentiableAt (by decide)
  have Pd:=P2.differentiableAt (by decide)
  have Zd:=Z2.differentiableAt (by decide)
  have sd:=s2.differentiableAt (by decide)
  have vd:=v2.differentiableAt (by decide)
  have Bd(i:Fin 2):DifferentiableAt ℝ (B μ F i) z:=by
    have D : DifferentiableAt ℝ (fun q=>2*Real.exp (2*F.p q)) z :=
      (pd.const_mul (2:ℝ)).exp.const_mul (2:ℝ)
    have hN : (2*Real.exp (2*F.p z):ℝ) ≠ 0 := by positivity
    have Hd : DifferentiableAt ℝ (d μ i F.Y) z := d_dd μ i Y2
    have E:B μ F i = d μ i F.Y * (fun q=>2*Real.exp (2*F.p q))⁻¹:=by
      funext q
      simp [B,div_eq_mul_inv]
    rw [E]
    exact Hd.mul (D.inv hN)
  have C1d(i:Fin 2):DifferentiableAt ℝ (C1 μ F i) z:=
    (d_dd μ i P2).add (((Bd i).const_mul 2).mul Zd)
  have C2d(i:Fin 2):DifferentiableAt ℝ (C2 μ F i) z:=
    (d_dd μ i Z2).sub (((Bd i).const_mul 2).mul Pd)
  have Td(i:Fin 2):DifferentiableAt ℝ (T μ F i) z:=
    ((d_dd μ i p2).mul Pd).add ((Bd i).mul Zd)
  have flux1d(i:Fin 2):DifferentiableAt ℝ (flux1 μ F i) z:=
    (Pd.mul (ρd.mul (C1d i))).add (Zd.mul (ρd.mul (C2d i)))
  have flux2d(i:Fin 2):DifferentiableAt ℝ (flux2 μ F i) z:=vd.mul (Td i)
  have flux3d(i:Fin 2):DifferentiableAt ℝ (flux3 μ F i) z:=
    ((vd.mul (d_dd μ i s2)).sub (sd.mul (d_dd μ i v2))).const_mul (1/2:ℝ)
  have D1(i:Fin 2):
      d μ i (flux1 μ F i) z =
      F.P z*d μ i (fun q=>F.ρ q*C1 μ F i q) z+
      F.Z z*d μ i (fun q=>F.ρ q*C2 μ F i q) z+
      F.ρ z*((C1 μ F i z)^2+(C2 μ F i z)^2)+
      2*F.ρ z*B μ F i z*(F.P z*C2 μ F i z-F.Z z*C1 μ F i z):=by
    unfold flux1
    rw [d_add μ i (f:=fun q=>F.P q*(F.ρ q*C1 μ F i q))
      (g:=fun q=>F.Z q*(F.ρ q*C2 μ F i q)) (Pd.mul (ρd.mul (C1d i))) (Zd.mul (ρd.mul (C2d i))),
      d_mul μ i (f:=F.P) (g:=fun q=>F.ρ q*C1 μ F i q) Pd (ρd.mul (C1d i)),
      d_mul μ i (f:=F.Z) (g:=fun q=>F.ρ q*C2 μ F i q) Zd (ρd.mul (C2d i))]
    unfold C1 C2
    ring
  have D2(i:Fin 2):d μ i (flux2 μ F i) z=
      R μ F i z*T μ F i z + (F.v z/F.ρ z)*d μ i (fun q=>F.ρ q*T μ F i q) z:=by
    unfold flux2 R
    rw [d_mul μ _ vd (Td i),d_mul μ _ ρd (Td i)]
    field_simp [hρ.ne']
    ring
  have D3(i:Fin 2):d μ i (flux3 μ F i) z=
      (1/2:ℝ)*(F.v z*d μ i (d μ i F.s) z-F.s z*d μ i (d μ i F.v) z):=by
    unfold flux3
    rw [d_const_mul μ i (1/2) (f:=fun q=>F.v q*d μ i F.s q-F.s q*d μ i F.v q)
      ((vd.mul (d_dd μ i s2)).sub (sd.mul (d_dd μ i v2))),
      d_sub μ i (f:=fun q=>F.v q*d μ i F.s q) (g:=fun q=>F.s q*d μ i F.v q)
        (vd.mul (d_dd μ i s2)) (sd.mul (d_dd μ i v2)),
      d_mul μ i (f:=F.v) (g:=d μ i F.s) vd (d_dd μ i s2),
      d_mul μ i (f:=F.s) (g:=d μ i F.v) sd (d_dd μ i v2)]
    ring
  have DF(i:Fin 2):d μ i (bulkFlux μ F i) z=
      d μ i (flux1 μ F i) z+d μ i (flux2 μ F i) z+d μ i (flux3 μ F i) z:=by
    unfold bulkFlux
    rw [d_add μ i (f:=fun q=>flux1 μ F i q+flux2 μ F i q) (g:=flux3 μ F i)
      ((flux1d i).add (flux2d i)) (flux3d i),d_add μ i (flux1d i) (flux2d i)]
  rcases he with ⟨h1,h2,hT,hv⟩
  unfold energyDensity divergence
  simp only [DF,D1,D2,D3,Fin.sum_univ_two]
  simp only [laplacian,divergence] at hT hv
  simp only [Fin.sum_univ_two] at h1 h2 hT hv
  unfold T W at *
  have hT' := congrArg (fun r:ℝ=>F.v z/F.ρ z*r) hT
  have HT : (F.v z/F.ρ z) * (-(F.ρ z/2) *
        ((d μ 0 (d μ 0 F.s) z+d μ 1 (d μ 1 F.s) z)+2*F.Λpot z*F.s z)) =
      -(F.v z/2)*((d μ 0 (d μ 0 F.s) z+d μ 1 (d μ 1 F.s) z)+2*F.Λpot z*F.s z):=by
    field_simp [hρ.ne']
  rw [HT] at hT'
  linear_combination (norm:=ring) F.P z*h1+F.Z z*h2+hT' - (F.s z/2)*hv

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
