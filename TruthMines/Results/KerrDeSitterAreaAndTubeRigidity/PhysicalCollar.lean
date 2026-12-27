module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.NormalizedHorizon
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CanonicalGeodesic
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicRodRates
import Mathlib.Tactic

/-! # Comparison data on the physical rod fields

There are no geodesic or first-variation inputs. The horizon hypothesis
controls the difference of log area *densities* along each horizon,
not their integrals. At both axes we compare the conical normalization
and the signed, commonly gauged twist through third order in axial length.
-/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open Radial


private theorem edge_radius {a b c d C M μ Λ : ℝ} (hc : 0≤C) (hm : 2*C^2≤M)
    {F : VacuumFields} (hF : F.Solves μ Λ (Rect a b c d)) (h : RegularEdges a b c d C F) :
    RadiusCollar a b c d M F := by
  have op : IsOpen (Rect a b c d) := isOpen_Ioo.prod isOpen_Ioo
  constructor
  · intro p i
    obtain ⟨hu,hv,_⟩ := h.bounds p i 0
    have hh : 0≤horizonDist a b p := le_min (sub_nonneg.mpr i.1.1.le) (sub_nonneg.mpr i.1.2.le)
    have ha : 0≤axisDist c d p := le_min (sub_nonneg.mpr i.2.1.le) (sub_nonneg.mpr i.2.2.le)
    have H := mul_le_mul (h.horizon p i) hv (abs_nonneg _) (mul_nonneg hc hh)
    have A := mul_le_mul hu (h.axis p i) (abs_nonneg _) hc
    have cM : C^2≤M := by nlinarith [sq_nonneg C]
    change |F.lapse p*F.axial p| ≤ M*min (horizonDist a b p) (axisDist c d p)
    rw [abs_mul,mul_min_of_nonneg _ _ (by linarith [sq_nonneg C] : 0≤M)]
    apply le_min
    · calc _ ≤ C^2*horizonDist a b p := by nlinarith [H]
           _ ≤ _ := mul_le_mul_of_nonneg_right cM hh
    · calc _ ≤ C^2*axisDist c d p := by nlinarith [A]
           _ ≤ _ := mul_le_mul_of_nonneg_right cM ha
  · intro p i j
    obtain ⟨hu,hv,hdu,hdv⟩ := h.bounds p i j
    have iu := (hF.Ureg.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)
    have iv := (hF.Vreg.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)
    change |directional (directions j) (fun q => F.lapse q*F.axial q) p|≤_
    rw [directional_mul_real (directions j) iu iv]
    calc _ ≤ _ := abs_add_le _ _
         _ ≤ M := by
           rw [abs_mul,abs_mul]
           nlinarith [mul_le_mul hdu hv (abs_nonneg _) hc,mul_le_mul hu hdv (abs_nonneg _) hc]

abbrev Uarc (F G : VacuumFields) := canonicalU (logAxial F.axial) F.twist (logAxial G.axial) G.twist
abbrev Yarc (F G : VacuumFields) := canonicalY (logAxial F.axial) F.twist (logAxial G.axial) G.twist

private theorem exp_logAxial {V : OrbitPlane→ℝ} {p : OrbitPlane} (v : 0<V p) :
    exp (logAxial V p) = V p^2 := by
  unfold logAxial
  rw [two_mul,exp_add,exp_log v];ring

private theorem numerical_rates {C L A l δ t y r b : ℝ}
    (hc : 1≤C) (hL : 0≤L) (hA : 0<A) (hAC : A≤C) (_ht : 0≤t)
    (ha : A≤C*t) (hl : |l|≤C) (ho : |δ|≤C) (hcon : |l-δ|≤C*t)
    (hy : |y|≤C*A) (hr : |r-l|≤L*|y|) (hb : |b|≤L*|y|) :
    |r-δ|≤L*C^2+2*C ∧ |A^2*b/A^3|≤L*C ∧ |r-δ|≤(L*C^2+C)*t := by
  have h0 : 0≤C := by linarith
  have lt := (abs_sub_le r l δ).trans (add_le_add hr (le_trans (abs_sub _ _) (add_le_add hl ho)))
  have non := mul_nonneg hL h0
  have ly := mul_le_mul_of_nonneg_left hy hL
  have z : |A^2*b/A^3|=|b|/A := by
    rw [show A^2*b/A^3=b/A by field_simp,abs_div,abs_of_pos hA]
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hAC non]
  · rw [z]
    apply (div_le_iff₀ hA).2
    nlinarith
  · have t₀ := (abs_sub_le r l δ).trans (add_le_add hr hcon)
    nlinarith [mul_le_mul_of_nonneg_left ha non]

/-- Bounds on the two metric fields imply the exact flux controls for the
canonical geodesic. No velocity of an unknown interpolation is assumed. -/
theorem open_physical_rods {a b c d C μ Λ : ℝ} (hC : 1≤C) {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (h : RegularRodPair a b c d C F G) :
    ∃ M : ℝ, C ≤ M ∧ OpenRodComparison a b c d M F G (Uarc F G) (Yarc F G) ∧
      RadiusCollar a b c d M F ∧ RadiusCollar a b c d M G := by
  have c0 : 0≤C := by linarith
  obtain ⟨L,hL,vel⟩ := velocity_bounds (hi:=exp C) (exp_pos (-C)) (sq_nonneg C)
  let M := L*C^2+2*C+L*C+2*C^2+1
  have lc := mul_nonneg hL c0
  have lcc := mul_nonneg hL (sq_nonneg C)
  have cM : C ≤ M := by dsimp [M]; nlinarith [sq_nonneg C]
  have m2 : 2*C^2≤M := by dsimp [M]; nlinarith
  have rates (p : OrbitPlane) (ip : p∈Rect a b c d) :
      |speed (Uarc F G) 0 p-offset F G p|≤M ∧
      |speed (Yarc F G) 0 p/(F.axial p)^3|≤M ∧
      |speed (Uarc F G) 0 p-offset F G p|≤M*axisDist c d p := by
    let u := logAxial F.axial p; let v := logAxial G.axial p
    let x := relX u v; let y := relY u (F.twist p) (G.twist p)
    have hA := (hF.positive p ip).2
    have aC := (abs_le.mp (h.firstEdges.bounds p ip 0).2.1).2
    have ha := (abs_le.mp (h.firstEdges.axis p ip)).2
    have lt := (h.bounded p ip 0).1
    have ix : x∈Icc (exp (-C)) (exp C) :=
      ⟨exp_le_exp.mpr (abs_le.mp lt).1,exp_le_exp.mpr (abs_le.mp lt).2⟩
    have eu : exp u=F.axial p^2 := exp_logAxial hA
    have yb : |y|≤C*F.axial p := by
      change |(G.twist p-F.twist p)/exp u|≤_
      rw [abs_div,abs_of_pos (exp_pos _),eu]
      apply (div_le_iff₀ (sq_pos_of_pos hA)).2
      nlinarith [h.signedTwist p ip]
    have vels := vel x ix y (yb.trans (by nlinarith [mul_le_mul_of_nonneg_left aC c0]))
    have lx : log x = v-u := log_exp _
    rw [lx] at vels
    have a := axisDist c d p
    have t0 : 0≤axisDist c d p := le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le)
    have est := numerical_rates hC hL hA aC t0 ha lt (h.bounded p ip 0).2.1
      (h.conical p ip) yb vels.1 vels.2
    have I := arc_initial u (F.twist p) v (G.twist p)
    change |deriv (arcU u (F.twist p) v (G.twist p)) 0-offset F G p|≤M ∧
      |deriv (arcY u (F.twist p) v (G.twist p)) 0/(F.axial p)^3|≤M ∧
      |deriv (arcU u (F.twist p) v (G.twist p)) 0-offset F G p|≤M*axisDist c d p
    rw [I.1,I.2,eu]
    refine ⟨est.1.trans ?_,est.2.1.trans ?_,est.2.2.trans (mul_le_mul_of_nonneg_right ?_ t0)⟩ <;>
      dsimp [M] <;> nlinarith [sq_nonneg C]
  refine ⟨M,cM,?_,edge_radius c0 m2 hF h.firstEdges,edge_radius c0 m2 hG h.secondEdges⟩
  constructor
  · intro p ip j
    obtain ⟨u,v,du,dv⟩ := h.firstEdges.bounds p ip j
    obtain ⟨_,o,doff,dy⟩ := h.bounded p ip j
    exact ⟨u.trans cM,v.trans cM,o.trans cM,(rates p ip).1,(rates p ip).2.1,doff.trans cM,
      du.trans cM,dv.trans cM,dy.trans cM⟩
  · intro p ip
    have hz : 0≤horizonDist a b p := le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le)
    exact (h.firstEdges.horizon p ip).trans (mul_le_mul_of_nonneg_right cM hz)
  · intro p ip
    have hz : 0≤axisDist c d p := le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le)
    exact ⟨(h.firstEdges.axis p ip).trans (mul_le_mul_of_nonneg_right cM hz),(rates p ip).2.2,
      (h.evenTwist p ip).trans (mul_le_mul_of_nonneg_right cM hz)⟩

theorem physical_rods {a b c d C μ Λ : ℝ} (hC : 1≤C) {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) :
    ∃ M : ℝ, 0 ≤ M ∧ MatchedRods a b c d M F G (Uarc F G) (Yarc F G) ∧
      RadiusCollar a b c d M F ∧ RadiusCollar a b c d M G := by
  obtain ⟨M,hM,r,hF',hG'⟩ := open_physical_rods hC hF hG h.toRegularRodPair
  refine ⟨M,by linarith,⟨r,?_⟩,hF',hG'⟩
  intro p ip
  exact (h.horizonDensity p ip).trans (mul_le_mul_of_nonneg_right hM
    (le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le)))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
