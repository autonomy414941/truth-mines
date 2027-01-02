module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedFourIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitSigmaAlongGeodesic
import Mathlib.Tactic

/-! # Genuine weighted orbit diameter under the spin bound.
The diameter belongs to the nondegenerate horizontal orbit metric h₂,
not to the area metric V²h₂. The reflected-edge minimizer and the
weighted Ricci contraction are the actual ones for the native geometry. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem native_orbit_diameter {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ M:ℝ}(hm:0<μ)(lam:0<Λ-2*M)
    (S:F.Solves μ Λ Ωπ)(twist:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (ha:ContDiff ℝ ∞ F.conformal)
    (even:∀x y,F.conformal (-x,y)=F.conformal (x,y)∧F.conformal (2*Real.pi-x,y)=F.conformal (x,y)∧
      F.conformal (x,-y)=F.conformal (x,y)∧F.conformal (x,2*Real.pi-y)=F.conformal (x,y))
    (spin:∀z∈Ωπ,rotationSq μ F z/Real.exp (2*F.conformal z)≤4*M)
    {p q:Plane}(hp:p∈Ωπ)(hq:q∈Ωπ):
    (finiteAreaDistance μ (orbitMetricFields F.conformal) Dπ p q)^2≤3*Real.pi^2/(Λ-2*M):=by
  let W:=orbitMetricFields F.conformal
  let r:=finiteAreaDistance μ W Dπ p q
  change r^2≤_
  by_cases r0:0<r
  swap
  · have E:r=0:=le_antisymm (le_of_not_gt r0) ENNReal.toReal_nonneg
    rw [E,zero_pow (by norm_num)]
    positivity
  obtain ⟨γ,J,Jo,inc,gs,e0,er,img,iso,unit,acc⟩:=orbit_h2_minimizing_geodesic hm ha even hp hq r0
  have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have K:ContDiffOn ℝ ∞ W.k Ωπ:=by change ContDiffOn ℝ ∞ (orbitMetricFields F.conformal).k _;rw [orbitMetricFields_k];exact ha.contDiffOn
  have C:ContinuousOn (completionDensity W) Dπ:=by
    change ContinuousOn (completionDensity (orbitMetricFields F.conformal)) _
    rw [funext (orbitMetricFields_density F.conformal)]
    exact (Real.continuous_exp.comp ha.continuous).continuousOn
  let σ:=fun s=>orbitSigma F 0 (γ s)
  let G:=fun t=>gaussianCurvature μ W (γ t)
  have T(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ γ t:=gs.contDiffAt (Jo.mem_nhds (inc ht))
  have GC:ContinuousOn G (Icc 0 r):=fun t ht=>
    ((gaussian_curvature_continuousAt (K.contDiffAt (O.mem_nhds (img ht)))).comp (T t ht).continuousAt).continuousWithinAt
  have σS(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 2 σ t:=by
    have U:=S.Ureg.contDiffAt (O.mem_nhds (img ht))
    have V:=S.Vreg.contDiffAt (O.mem_nhds (img ht))
    obtain ⟨up,vp⟩:=S.positive _ (img ht)
    have H:ContDiffAt ℝ 2 (orbitSigma F 0) (γ t):=
      (contDiffAt_const.sub (U.log up.ne')).sub (V.log vp.ne')
    exact H.comp t ((T t ht).of_le (by simp))
  have Ric(t:ℝ)(ht:t∈Icc 0 r):Λ-2*M≤G t+deriv (deriv σ) t-(deriv σ t)^2/2:=by
    obtain ⟨x,xe,⟨P⟩⟩:=every _ (img ht)
    have H:=native_orbit_sigma_jets (C:=0) hm ha P S twist xe.symm Jo gs (inc ht) (unit t ht) (acc t ht)
    have E:=orbitMetric_einstein_curvature S (img ht)
    have spinT:=(starRotation_unit_sq hm.ne' (S.positive _ (img ht)).2 (unit t ht)).trans (spin _ (img ht))
    dsimp only at H
    change G t=Λ/3-orbitRealWeyl μ Λ F (γ t) at E
    change deriv (deriv σ) t=_ at H
    rw [H,E]
    linarith only [spinT,sq_nonneg (scalarSpeed (orbitLogRatio F) (γ t) (deriv γ t).1 (deriv γ t).2)]
  let φ:=fun s:ℝ=>Real.sin (Real.pi/r*s)
  have fs:ContDiff ℝ ∞ φ:=Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have f0:φ 0=0:=by simp [φ]
  have fr:φ r=0:=by
    have E:Real.pi/r*r=Real.pi:=by field_simp [r0.ne']
    simp [φ,E]
  have minimal:finiteAreaDistance μ W Dπ (γ 0) (γ r)=r:=by rw [e0,er]
  have acc':∀t∈Icc 0 r,
      HasDerivAt (deriv γ) (-(directional (deriv γ t) W.k (γ t))•deriv γ t+
        directional (rotateTangent μ (deriv γ t)) W.k (γ t)•rotateTangent μ (deriv γ t)) t:=by
    intro t ht
    rw [←conformal_acceleration_frame hm.ne',show W.k=F.conformal from orbitMetricFields_k _]
    exact acc t ht
  have I:=actual_geodesic_transverse_index hm.ne' C O OD (fun z _=>by norm_num [W,orbitMetricFields])
    K Jo r0 inc gs fs.contDiffOn img unit acc' GC minimal f0 fr
  exact weighted_four_sine_bound r0 lam σS GC Ric I

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
