/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetBochner
import Mathlib.Tactic

/-! # The symmetric hyperbolic target Hessian square for EF2

The existing second target square uses the ordered tensor
Hess Y − 4 dw ⊗ dY. The actual symmetric target Hessian uses
Hess Y − 2(dw ⊗ dY + dY ⊗ dw). The difference is exactly eight
times the real Gram determinant of the two normalized covectors.
This converts the already proved chart-level Bochner identity to
the symmetric norm used by the finite EF2 critical-point algebra.
No extension from that chart identity to an additional domain or
boundary maximum principle is asserted. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

/-- The second target square with the actual symmetric horizontal
covariant Hessian of Y, and the same actual drift entry. -/
def secondTargetSymSq (μ:ℝ)(F:Fields)(p:OrbitPlane):ℝ:=
  (scale F.k p/(F.axial p)^2)^2*
    (sqnorm μ (fun i j=>orbitHess (conformalBase μ F.k) F.twist i j p-
      2*(d (logRadius F) p i*d F.twist p j+d (logRadius F) p j*d F.twist p i))+
      (conformalDot μ (logDensity F) F.twist p)^2)

private theorem symmetric_rankOne_sqnorm (μ:ℝ)(H:Mat)(u v:CoV)(hsym:H 1 0=H 0 1):
    sqnorm μ (fun i j=>H i j-4*u i*v j)=
      sqnorm μ (fun i j=>H i j-2*(u i*v j+u j*v i))+
        8*(dot μ u u*dot μ v v-(dot μ u v)^2):=by
  unfold sqnorm dot
  dsimp only
  rw [hsym]
  ring

theorem secondTargetSym_nonneg (μ:ℝ)(F:Fields)(p:OrbitPlane):0≤secondTargetSymSq μ F p:=by
  unfold secondTargetSymSq sqnorm dot
  simp only [←sq]
  positivity

/-- Exact difference of the ordered and symmetric tensor squares.
The Hessian symmetry is that of the genuine conformal metric,
not a hypothesis on an arbitrary tensor representing that Hessian. -/
theorem secondTargetSq_eq_symmetric {μ:ℝ}(hm:μ≠0){F:Fields}{p:OrbitPlane}
    (hk:DifferentiableAt ℝ F.k p)(hY:ContDiffAt ℝ 2 F.twist p)(hV:F.axial p≠0):
    secondTargetSq μ F p=secondTargetSymSq μ F p+
      8*(gradSq μ F.k (logRadius F) p*spinSq μ F p-(spinPair μ F (logRadius F) p)^2):=by
  let H:Mat:=fun i j=>orbitHess (conformalBase μ F.k) F.twist i j p
  let u:CoV:=d (logRadius F) p
  let v:CoV:=d F.twist p
  have hs:H 1 0=H 0 1:=by
    dsimp [H]
    rw [conformal_orbitHess hm hk,conformal_orbitHess hm hk,orbitD_comm_of_C2 hY 1 0]
    norm_num [flatBaseEntry]
    ring
  have E:(fun i j=>spinHess μ F p i j-2*u i*v j)=(fun i j=>H i j-4*u i*v j):=by
    funext i j
    unfold spinHess H u v
    ring
  unfold secondTargetSq secondTargetSymSq
  change (scale F.k p/(F.axial p)^2)^2*
    (sqnorm μ (fun i j=>spinHess μ F p i j-2*u i*v j)+(conformalDot μ (logDensity F) F.twist p)^2)=
      (scale F.k p/(F.axial p)^2)^2*
        (sqnorm μ (fun i j=>H i j-2*(u i*v j+u j*v i))+(conformalDot μ (logDensity F) F.twist p)^2)+_
  rw [E,symmetric_rankOne_sqnorm μ H u v hs]
  unfold gradSq spinSq spinPair pairing rotationSq
  simp only [dot_forms]
  field_simp [hV]
  ring

/-- Actual normalized Gram determinant, expressed as a single real
square with the conformal inverse metric and axial normalization. -/
theorem targetGram_eq_square (μ:ℝ)(F:Fields)(p:OrbitPlane)(hV:F.axial p≠0):
    gradSq μ F.k (logRadius F) p*spinSq μ F p-(spinPair μ F (logRadius F) p)^2=
      (scale F.k p/(F.axial p)^2)^2*μ⁻¹^2*
        (d (logRadius F) p 0*d F.twist p 1-d (logRadius F) p 1*d F.twist p 0)^2:=by
  unfold gradSq spinSq spinPair pairing rotationSq
  simp only [dot_forms,dot]
  field_simp [hV]
  ring

theorem targetGram_nonneg (μ:ℝ)(F:Fields)(p:OrbitPlane)(hV:F.axial p≠0):
    0≤gradSq μ F.k (logRadius F) p*spinSq μ F p-(spinPair μ F (logRadius F) p)^2:=by
  rw [targetGram_eq_square μ F p hV]
  positivity

/-- The exact algebraic remainder conversion:
P=|dw|², B=|V⁻²dY|², C=⟨dw,V⁻²dY⟩,
E=4P+B and det=4(PB−C²). -/
theorem target_energy_residual_symmetric {μ:ℝ}(hm:μ≠0){F:Fields}{p:OrbitPlane}
    (hk:DifferentiableAt ℝ F.k p)(hY:ContDiffAt ℝ 2 F.twist p)(hV:F.axial p≠0):
    let pSq:=gradSq μ F.k (logRadius F) p
    let bSq:=spinSq μ F p
    let pair:=spinPair μ F (logRadius F) p
    4*firstTargetSq μ F p+secondTargetSq μ F p+8*pSq^2+4*pair^2+bSq^2/2=
      4*firstTargetSq μ F p+secondTargetSymSq μ F p+(4*pSq+bSq)^2/2+4*(pSq*bSq-pair^2):=by
  dsimp only
  rw [secondTargetSq_eq_symmetric hm hk hY hV]
  ring

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- The symmetric form of the already established target-energy
identity, with exactly its original circular Einstein chart,
shift and smoothness hypotheses. The energy in EF2 is twice the
existing target energy. -/
theorem target_energy_identity_symmetric_of_components {F:Fields}{Ω:Set OrbitPlane}{μ Λ:ℝ}
    (hm:0<μ)(hΩ:IsOpen Ω)(S:F.Solves μ Λ Ω){y:OrbitPlane}(hp:y∈Ω)
    (hRic:AreaWarpedRicciComponents μ Λ F y)(V3:ContDiffAt ℝ 3 F.axial y)(Y3:ContDiffAt ℝ 3 F.twist y) :
    let w:=logRadius F
    let E:=2*energy μ F y
    lap μ F.k (logDensity F) (energy μ F) y=
      4*firstTargetSq μ F y+secondTargetSymSq μ F y+
      E^2/2+4*(gradSq μ F.k w y*spinSq μ F y-(spinPair μ F w y)^2)+
      2*(2*Λ/(F.axial y)^2)*E:=by
  let y:=proj (c p)
  let w:=logRadius F
  let e:=energy μ F y
  have N:=P.regular.isOpen.mem_nhds P.interior
  have v:=S.Vreg.contDiffAt N
  have nv:=(S.positive _ P.interior).2
  have k:ContDiffAt ℝ 2 F.k y:=(S.Areg.contDiffAt N).add (v.log nv.ne')
  have old:=target_energy_identity hm P S twist V3 Y3
  have conv:=target_energy_residual_symmetric hm.ne'
    (k.differentiableAt (by norm_num)) (Y3.of_le (by norm_num)) nv.ne'
  have E:=energy_eq_components μ F (v.differentiableAt (by norm_num)) nv
  have hE:2*e=4*gradSq μ F.k w y+spinSq μ F y:=by
    change 2*energy μ F y=_
    rw [E]
    ring
  dsimp only at old conv ⊢
  change lap μ F.k (logDensity F) (energy μ F) y=_
  calc
    _ = 2*(2*firstTargetSq μ F y+secondTargetSq μ F y/2+
          4*(gradSq μ F.k w y)^2+2*(spinPair μ F w y)^2+(spinSq μ F y)^2/4+
          (4*Λ/(F.axial y)^2)*e):=by linarith only [old]
    _ = (4*firstTargetSq μ F y+secondTargetSq μ F y+8*(gradSq μ F.k w y)^2+
        4*(spinPair μ F w y)^2+(spinSq μ F y)^2/2)+2*(2*Λ/(F.axial y)^2)*(2*e):=by ring
    _ = _ := by rw [conv,←hE]

theorem target_energy_identity_symmetric {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : F.IsShift μ shift Ω)
    (V3 : ContDiffAt ℝ 3 F.axial (proj (c p))) (Y3 : ContDiffAt ℝ 3 F.twist (proj (c p))) :
    let y:=proj (c p)
    let w:=logRadius F
    let E:=2*energy μ F y
    lap μ F.k (logDensity F) (energy μ F) y=
      4*firstTargetSq μ F y+secondTargetSymSq μ F y+
      E^2/2+4*(gradSq μ F.k w y*spinSq μ F y-(spinPair μ F w y)^2)+
      2*(2*Λ/(F.axial y)^2)*E:=by
  let y:=proj (c p)
  let w:=logRadius F
  let e:=energy μ F y
  have N:=P.regular.isOpen.mem_nhds P.interior
  have v:=S.Vreg.contDiffAt N
  have nv:=(S.positive _ P.interior).2
  have k:ContDiffAt ℝ 2 F.k y:=(S.Areg.contDiffAt N).add (v.log nv.ne')
  have old:=target_energy_identity hm P S twist V3 Y3
  have conv:=target_energy_residual_symmetric hm.ne'
    (k.differentiableAt (by norm_num)) (Y3.of_le (by norm_num)) nv.ne'
  have E:=energy_eq_components μ F (v.differentiableAt (by norm_num)) nv
  have hE:2*e=4*gradSq μ F.k w y+spinSq μ F y:=by
    change 2*energy μ F y=_
    rw [E]
    ring
  dsimp only at old conv ⊢
  change lap μ F.k (logDensity F) (energy μ F) y=_
  calc
    _ = 2*(2*firstTargetSq μ F y+secondTargetSq μ F y/2+
          4*(gradSq μ F.k w y)^2+2*(spinPair μ F w y)^2+(spinSq μ F y)^2/4+
          (4*Λ/(F.axial y)^2)*e):=by linarith only [old]
    _ = (4*firstTargetSq μ F y+secondTargetSq μ F y+8*(gradSq μ F.k w y)^2+
        4*(spinPair μ F w y)^2+(spinSq μ F y)^2/2)+2*(2*Λ/(F.axial y)^2)*(2*e):=by ring
    _ = _ := by
  exact target_energy_identity_symmetric_of_components hm P.regular.isOpen S P.interior
    (fun i j=>WarpedChart.ricci_identity hm P S (twist_of_isShift twist P.interior) (.inl i) (.inl j)) V3 Y3

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
end
