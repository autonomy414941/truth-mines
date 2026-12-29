module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodPhysicalVariables
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonFlux
import Mathlib.Tactic

/-! # Uniqueness of the normalized orbit potentials on a common rectangle

The inputs are two solutions of the reduced equations, the hyperbolic
geodesic joining their actual endpoint fields, and field-level collar rates.
No inequality on a derivative of the constraint and no zero-flux limit is
assumed. This is a fixed-modulus, fixed-twist-gauge comparison of the
reduced variables, not a classification based on two total areas. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian


/-- First-order boundary data. In particular the normalized twists agree
to sufficiently high order on *both* axis rods, not just at a gauge point.
Tangential currents are not prescribed. -/
structure OpenRodComparison (a b c d M : ℝ) (F G : VacuumFields) (u W : ℝ→OrbitPlane→ℝ) : Prop where
  bound : ∀ p∈Ioo a b ×ˢ Ioo c d, ∀i : Fin 2,
    let D:=directional (directions i)
    |F.lapse p|≤M ∧ |F.axial p|≤M ∧ |offset F G p|≤M ∧ |speed u 0 p-offset F G p|≤M ∧
    |speed W 0 p/(F.axial p)^3|≤M ∧ |D (offset F G) p|≤M ∧ |D F.lapse p|≤M ∧
    |D F.axial p|≤M ∧ |D F.twist p|≤M
  horizonLapse : ∀ p∈Ioo a b ×ˢ Ioo c d,
    |F.lapse p|≤M*min (p.1-a) (b-p.1)
  axis : ∀ p∈Ioo a b ×ˢ Ioo c d,
    let t:=min (p.2-c) (d-p.2); |F.axial p|≤M*t ∧ |speed u 0 p-offset F G p|≤M*t ∧
      |directional (directions 1) F.twist p|≤M*t

structure MatchedRods (a b c d M : ℝ) (F G : VacuumFields) (u W : ℝ→OrbitPlane→ℝ) : Prop
    extends OpenRodComparison a b c d M F G u W where
  horizonDensity : ∀ p∈Ioo a b ×ˢ Ioo c d, |offset F G p|≤M*min (p.1-a) (b-p.1)

theorem VacuumFields.Solves.kreg {F : VacuumFields} {μ Λ : ℝ} {Ω : Set OrbitPlane}
    (h : F.Solves μ Λ Ω) : ContDiffOn ℝ 2 F.k Ω :=
  h.Areg.add (h.Vreg.log (fun p ip => (h.positive p ip).2.ne'))

private theorem VacuumFields.Solves.ureg {F : VacuumFields} {μ Λ : ℝ} {Ω : Set OrbitPlane}
    (h : F.Solves μ Λ Ω) : ContDiffOn ℝ 2 (logAxial F.axial) Ω :=
  contDiffOn_const.mul (h.Vreg.log (fun p ip => (h.positive p ip).2.ne'))

/-- Equality of the actual axial norm, twist and conformal factor, at every
interior point. The lapse is not part of this conclusion. -/
theorem horizon_comparison_of_flux {μ Λ a b c d M H : ℝ} (hm : μ≠0) (hl : 0<Λ) (hx : a<b) (hy : c<d)
    (hM : 0≤M) {F G : VacuumFields} {u W : ℝ→OrbitPlane→ℝ}
    (hF : F.Solves μ Λ (Ioo a b ×ˢ Ioo c d)) (hG : G.Solves μ Λ (Ioo a b ×ˢ Ioo c d))
    (geo : PlaneGeodesic u W a b c d)
    (u0 : u 0=logAxial F.axial) (u1 : u 1=logAxial G.axial)
    (w0 : W 0=F.twist) (w1 : W 1=G.twist)
    (du : ContDiffOn ℝ 1 (speed u 0) (Ioo a b ×ˢ Ioo c d))
    (dw : ContDiffOn ℝ 1 (speed W 0) (Ioo a b ×ˢ Ioo c d))
    (flux : Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ)
      (routhianVariationFlux F.lapse F.axial F.twist (offset F G) (speed u 0) (speed W 0)))
      (𝓝[>] 0) (𝓝 H))
    (scale : (∀ p∈Ioo a b ×ˢ Ioo c d, |offset F G p|≤M*(p.1-a)) ∨
      (∀ p∈Ioo a b ×ˢ Ioo c d, |u 1 p-u 0 p-offset F G p|≤M*(p.2-c))) :
    H ≤ 0 ∧ (H = 0 →
    ∀ p∈Ioo a b ×ˢ Ioo c d,
      G.axial p=F.axial p ∧ G.twist p=F.twist p ∧ G.conformal p=F.conformal p) := by
  let Ω := Ioo a b ×ˢ Ioo c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  let δ:=offset F G
  have hd : ContDiffOn ℝ 2 δ Ω:=hG.kreg.sub hF.kreg
  have hk : (fun q => F.k q+δ q)=G.k := by funext q; dsimp only [δ,offset]; ring
  have z : (0:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have o : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  let X:=px u W; let Z:=py u W
  let B:=conformalLaplacian μ F.k; let D:=conformalLaplacian μ δ
  let K:=fun (p : OrbitPlane) (s : ℝ) => F.k p+δ p*s
  have ends (p : OrbitPlane) (i : p∈Ω) :
      constraint Λ μ (B p) (D p) (K p) (atPoint u p) (X p) (Z p) 0 =
      constraint Λ μ (B p) (D p) (K p) (atPoint u p) (X p) (Z p) 1 := by
    have atO := op.mem_nhds i
    have f:=endpoint_constraint (hF.Vreg.contDiffAt atO) (hF.Areg.contDiffAt atO)
      (hF.positive p i).1.ne' (hF.positive p i).2 (hF.equationA p i) (hF.equationV p i)
    have g:=endpoint_constraint (hG.Vreg.contDiffAt atO) (hG.Areg.contDiffAt atO)
      (hG.positive p i).1.ne' (hG.positive p i).2 (hG.equationA p i) (hG.equationV p i)
    have la:=laplacian_add (μ:=μ) (hF.kreg.contDiffAt atO) (hd.contDiffAt atO)
    rw [hk] at la
    have u₀ : DifferentiableAt ℝ (u 0) p := u0 ▸ (hF.ureg.contDiffAt atO).differentiableAt (by norm_num)
    have u₁ : DifferentiableAt ℝ (u 1) p := u1 ▸ (hG.ureg.contDiffAt atO).differentiableAt (by norm_num)
    have y₀ : DifferentiableAt ℝ (W 0) p := w0 ▸ (hF.Yreg.contDiffAt atO).differentiableAt (by norm_num)
    have y₁ : DifferentiableAt ℝ (W 1) p := w1 ▸ (hG.Yreg.contDiffAt atO).differentiableAt (by norm_num)
    rw [constraint_fields geo z i u₀ y₀,constraint_fields geo o i u₁ y₁,u0,w0,u1,w1]
    simp only [K,mul_zero,mul_one,add_zero]
    rw [show F.k p+δ p=G.k p from congrFun hk p]
    change 2*conformalLaplacian μ F.k p+_ = 2*(conformalLaplacian μ F.k p+conformalLaplacian μ δ p)+_
    rw [←la]
    exact f.trans g.symm
  let R:=routhianFirstVarResidual μ Λ F.axial F.conformal F.twist δ (speed u 0) (speed W 0)
  have r (p : OrbitPlane) (i : p∈Ω) :
      rate Λ μ (D p) (K p) (atPoint u p) (X p) (Z p) 0=R p := by
    have atO:=op.mem_nhds i
    have us : DifferentiableAt ℝ (u 0) p := u0 ▸ (hF.ureg.contDiffAt atO).differentiableAt (by norm_num)
    have ys : DifferentiableAt ℝ (W 0) p := w0 ▸ (hF.Yreg.contDiffAt atO).differentiableAt (by norm_num)
    rw [rate_fields geo z i us ys ((du.contDiffAt atO).differentiableAt (by norm_num))
      ((dw.contDiffAt atO).differentiableAt (by norm_num)),u0,w0,mul_zero,add_zero]
    exact physical_rate ((hF.Vreg.contDiffAt atO).differentiableAt (by norm_num)) (hF.positive p i).2
  have SG (p : OrbitPlane) (i : p∈Ω) : R p≤0 := by
    have dk (s : ℝ) : HasDerivAt (K p) (δ p) s := by
      simpa [K] using ((hasDerivAt_id s).const_mul (δ p)).const_add (F.k p)
    have dk' : deriv (K p)=fun _ => δ p := funext fun s => (dk s).deriv
    rw [←r p i]
    exact (segment_rigidity hl hm (Y:=atPoint W p) (fun s it =>
      ⟨(dk s).differentiableAt,(geo.slices it i).1, by rw [dk']; exact hasDerivAt_const s (δ p),
        (geo.slices it i).2.2⟩) (ends p i)).1
  have sign := horizon_area_density_relative_entropy_uniqueness hm hF.Ureg hF.Vreg hF.Yreg hd du dw
    hF.Areg.continuousOn hF.positive hF.equationV hF.equationU hF.equationY SG flux
  have mid : ((a+b)/2,(c+d)/2)∈Ω := ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  refine ⟨sign.1 ⟨_,mid⟩, ?_⟩
  intro hH
  have V0 := sign.2.2 hH
  have E (p : OrbitPlane) (i : p∈Ω) : u 1 p-u 0 p=2*δ p ∧ W 1 p=W 0 p ∧ (X p).V 1=(X p).V 0 ∧ (Z p).V 1=(Z p).V 0 :=
    rod_endpoints hl hm (Y:=atPoint W p) (fun _ s => geo.slices s i) (ends p i) ((r p i).trans (V0 p i))
  intro p i
  have eq : u 1 p-u 0 p=0 := by
    rcases scale with hor|axis
    · let f := fun x => u 1 (x,p.2)-u 0 (x,p.2)
      have hder : ∀x∈Ioo a b, HasDerivAt f 0 x := by
        intro x ix
        have P := (geo.horizontal p.2 i.2).smoothU
        exact ((spatial_derivatives P o ix).1.sub (spatial_derivatives P z ix).1).congr_deriv
          (sub_eq_zero.mpr (E (x,p.2) ⟨ix,i.2⟩).2.2.1)
      have hsmall : ∀x∈Ioo a b, |f x|≤(2*M)*(x-a) := by
        intro x ix
        have j : (x,p.2)∈Ω:=⟨ix,i.2⟩
        change |u 1 (x,p.2)-u 0 (x,p.2)|≤_
        rw [(E _ j).1, abs_mul]; norm_num only [abs_of_pos (show (0:ℝ)<2 by norm_num)]
        linarith [hor _ j]
      exact zero_of_horizon_normalization (by positivity) hder hsmall p.1 i.1
    · let f := fun y => u 1 (p.1,y)-u 0 (p.1,y)
      have hder : ∀y∈Ioo c d, HasDerivAt f 0 y := by
        intro y iy
        have P := (geo.vertical p.1 i.1).smoothU
        exact ((spatial_derivatives P o iy).1.sub (spatial_derivatives P z iy).1).congr_deriv
          (sub_eq_zero.mpr (E (p.1,y) ⟨i.1,iy⟩).2.2.2)
      have hsmall : ∀y∈Ioo c d, |f y|≤(2*M)*(y-c) := by
        intro y iy
        have j : (p.1,y)∈Ω:=⟨i.1,iy⟩
        have hs:=axis _ j
        change |u 1 (p.1,y)-u 0 (p.1,y)-δ (p.1,y)|≤M*(y-c) at hs
        rw [(E _ j).1,show 2*δ (p.1,y)-δ (p.1,y)=δ (p.1,y) by ring] at hs
        change |u 1 (p.1,y)-u 0 (p.1,y)|≤_
        rw [(E _ j).1,abs_mul]; norm_num only [abs_of_pos (show (0:ℝ)<2 by norm_num)]
        linarith
      exact zero_of_horizon_normalization (by positivity) hder hsmall p.2 i.2
  have dz : δ p=0 := by linarith [(E p i).1]
  rw [u0,u1] at eq
  have logs : Real.log (G.axial p)=Real.log (F.axial p) := by unfold logAxial at eq; linarith
  have axial := congrArg Real.exp logs
  rw [Real.exp_log (hG.positive p i).2,Real.exp_log (hF.positive p i).2] at axial
  have eqY := (E p i).2.1
  rw [w0,w1] at eqY
  refine ⟨axial,eqY,?_⟩
  change (G.conformal p+Real.log (G.axial p))-(F.conformal p+Real.log (F.axial p))=0 at dz
  linarith


/-- Matching pointwise densities on both horizons is a sufficient special case. -/
theorem horizon_equality {μ Λ a b c d M : ℝ} (hm : μ≠0) (hl : 0<Λ) (hx : a<b) (hy : c<d)
    (hM : 0≤M) {F G : VacuumFields} {u W : ℝ→OrbitPlane→ℝ}
    (hF : F.Solves μ Λ (Ioo a b ×ˢ Ioo c d)) (hG : G.Solves μ Λ (Ioo a b ×ˢ Ioo c d))
    (geo : PlaneGeodesic u W a b c d)
    (u0 : u 0=logAxial F.axial) (u1 : u 1=logAxial G.axial)
    (w0 : W 0=F.twist) (w1 : W 1=G.twist)
    (du : ContDiffOn ℝ 1 (speed u 0) (Ioo a b ×ˢ Ioo c d))
    (dw : ContDiffOn ℝ 1 (speed W 0) (Ioo a b ×ˢ Ioo c d))
    (rods : MatchedRods a b c d M F G u W) :
    ∀ p∈Ioo a b ×ˢ Ioo c d,
      G.axial p=F.axial p ∧ G.twist p=F.twist p ∧ G.conformal p=F.conformal p := by
  have op : IsOpen (Ioo a b ×ˢ Ioo c d : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  let δ := offset F G
  have flux:=horizon_flux_zero_of_rod_bounds (μ:=μ) hx hy hM F.lapse F.axial F.twist
    δ (speed u 0) (speed W 0) (fun p i => ⟨(hF.Ureg.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num),
    (hF.Vreg.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)⟩) rods.bound (fun p ip => ⟨rods.horizonLapse p ip,rods.horizonDensity p ip⟩) rods.axis
  exact (horizon_comparison_of_flux hm hl hx hy hM hF hG geo u0 u1 w0 w1 du dw flux
    (Or.inl fun p ip => (rods.horizonDensity p ip).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hM))).2 rfl

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
