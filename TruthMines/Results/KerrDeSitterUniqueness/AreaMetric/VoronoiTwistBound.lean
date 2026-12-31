module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeTwistRange
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisGeodesic
import Mathlib.Tactic

/-! # The normalized twist bound on a genuine distance Voronoi cell.
A continuous clamping of the rectangle extends the two true distances.
The strict positive-part current vanishes in a neighborhood of the actual
bisector, not a coordinate bisector. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

def clampOrbitRectangle (q:Plane):Plane:=(max 0 (min Real.pi q.1),max 0 (min Real.pi q.2))
theorem clampOrbitRectangle_continuous:Continuous clampOrbitRectangle:=
  (continuous_const.max (continuous_const.min continuous_fst)).prodMk
  (continuous_const.max (continuous_const.min continuous_snd))
theorem clampOrbitRectangle_mem(q:Plane):clampOrbitRectangle q∈Dπ:=
  ⟨⟨le_max_left _ _,max_le Real.pi_pos.le (min_le_left _ _)⟩,
    ⟨le_max_left _ _,max_le Real.pi_pos.le (min_le_left _ _)⟩⟩
theorem clampOrbitRectangle_eq {q:Plane}(hq:q∈Dπ):clampOrbitRectangle q=q:=by
  ext <;> simp [clampOrbitRectangle,min_eq_right hq.1.2,min_eq_right hq.2.2,
    max_eq_right hq.1.1,max_eq_right hq.2.1]

theorem voronoi_twist_fourth_bound {μ Λ m k A c₀:ℝ}{F:Fields}{u v:Plane→ℝ}
    (Λ0:0<Λ)(m0:0<m)(k0:0<k)(A0:0≤A)
    (S:F.Solves μ Λ Ωπ)(us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)
    (vp:∀q∈Dπ,0<v q)
    {d₁ d₂ Q:Plane→ℝ}
    (d₁c:ContinuousOn d₁ Dπ)(d₂c:ContinuousOn d₂ Dπ)
    (sum:∀q∈Dπ,m≤d₁ q+d₂ q)
    (eqY:∀q∈Dπ,d₁ q=d₂ q→q.2∈Ioo 0 Real.pi)
    (Vs:∀q∈Dπ,k*min (d₁ q) (d₂ q)≤F.axial q)
    (Ybound:∀q∈Dπ,|F.twist q-c₀|≤A)
    (Qs:∀q∈Dπ,d₁ q≤d₂ q→ContDiffAt ℝ ∞ Q q)
    (QId:∀q∈Dπ,q.2∈Ioo 0 Real.pi→Q q=normalizedTwist F c₀ (-4) q):
    ∀p∈Dπ,d₁ p<d₂ p→|Q p|≤A/(k*(m/2))^4 := by
  let l:=d₁∘clampOrbitRectangle
  let r:=d₂∘clampOrbitRectangle
  let cell:Set Plane:={q|l q<r q}
  have lc:Continuous l:=d₁c.comp_continuous clampOrbitRectangle_continuous clampOrbitRectangle_mem
  have rc:Continuous r:=d₂c.comp_continuous clampOrbitRectangle_continuous clampOrbitRectangle_mem
  have co:IsOpen cell:=isOpen_lt lc rc
  have closed:closure cell⊆{q|l q≤r q}:=
    closure_minimal (fun z hz=>by change l z<r z at hz;change l z≤r z;exact hz.le) (isClosed_le lc rc)
  have L(q:Plane)(hq:q∈Dπ):l q=d₁ q:=by unfold l Function.comp;rw [clampOrbitRectangle_eq hq]
  have R(q:Plane)(hq:q∈Dπ):r q=d₂ q:=by unfold r Function.comp;rw [clampOrbitRectangle_eq hq]
  have le'(q:Plane)(hq:q∈Dπ)(hc:q∈closure cell):d₁ q≤d₂ q:=by
    have H:=closed hc
    change l q≤r q at H
    simpa only [L q hq,R q hq] using H
  have Qreg(q:Plane)(hq:q∈Dπ∩closure cell):ContDiffAt ℝ ∞ Q q:=Qs q hq.1 (le' q hq.1 hq.2)
  let B:=A/(k*(m/2))^4
  have B0:0≤B:=div_nonneg A0 (by positivity)
  have frontier(q:Plane)(hq:q∈Dπ)(hc:q∈closure cell)(hn:q∉cell):|Q q|≤B:=by
    have H:d₂ q≤d₁ q:=by change ¬l q<r q at hn;rw [L q hq,R q hq] at hn;exact le_of_not_gt hn
    have E:d₁ q=d₂ q:=le_antisymm (le' q hq hc) H
    have hy:=eqY q hq E
    have v0:0<F.axial q:=by rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vp _ hq)
    have bound:=sum q hq
    have H':k*(m/2)≤F.axial q:=(mul_le_mul_of_nonneg_left (show m/2≤min (d₁ q) (d₂ q) by rw [E,min_self];linarith only [bound,E]) k0.le).trans (Vs q hq)
    have e:normalizedTwist F c₀ (-4) q=(F.twist q-c₀)/(F.axial q)^4:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F c₀ 4 v0
    rw [QId q hq hy,e,abs_div,abs_of_nonneg (pow_nonneg v0.le _)]
    have D0:0<(k*(m/2))^4:=pow_pos (mul_pos k0 (half_pos m0)) _
    exact (div_le_div_of_nonneg_right (Ybound q hq) (pow_nonneg v0.le _)).trans
      (div_le_div_of_nonneg_left A0 D0 (pow_le_pow_left₀ (mul_pos k0 (half_pos m0)).le H' _))
  let w:=fun q:Plane=>orbitRadius F q*(F.axial q)^4
  have FU:ContDiff ℝ ∞ F.lapse:=by rw [funext U];exact (Real.contDiff_sin.comp contDiff_fst).mul us
  have FV:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have ws:ContDiff ℝ ∞ w:=(FU.mul FV).mul (FV.pow 4)
  have wz(q:Plane)(hq:q∈Dπ∩cell)(e:q.1=0∨q.1=Real.pi∨q.2=0∨q.2=Real.pi):w q=0:=by
    rcases e with h|h|h|h <;> simp [w,orbitRadius,U,V,h,Real.sin_pi]
  have wp(q:Plane)(hq:q∈Ωπ):0<w q:=
    mul_pos (mul_pos (S.positive _ hq).1 (S.positive _ hq).2) (pow_pos (S.positive _ hq).2 _)
  have law(q:Plane)(hq:q∈Ωπ):conformalDiv μ w Q q=
      w q*Q q*(4*Λ*Real.exp (2*F.conformal q)+2*rotationSq μ F q):=by
    have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
    have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    have H:Q=ᶠ[𝓝 q]normalizedTwist F c₀ (-4):=
      (show ∀ᶠ z in 𝓝 q,z∈Ωπ from O.mem_nhds hq).mono fun z hz=>QId z (OD hz) hz.2
    rw [conformalDiv_germ_congr μ w H,QId q (OD hq) hq.2]
    exact normalizedTwist_fourth_flux O S hq c₀
  have C0(q:Plane):0<4*Λ*Real.exp (2*F.conformal q)+2*rotationSq μ F q:=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by norm_num) (by unfold rotationSq conformalDot; simp only [←sq]; positivity))
  have both(T:ℝ)(T0:B<T):∀p∈Dπ∩cell,Q p≤T ∧ -Q p≤T:=by
    have pos:∀p∈Dπ∩cell,Q p≤T:=
      weighted_positive_part_on_cell (μ:=μ) Real.pi_pos Real.pi_pos co
        (fun z hz=>(Qreg z hz).of_le (by simp))
        (fun z hz hc hn=>(le_abs_self _ |>.trans (frontier z hz hc hn)).trans_lt T0)
        (fun z _=>ws.contDiffAt.of_le (by simp)) wz wp
        (fun z hz H=>by rw [law z hz.1];exact mul_pos (mul_pos (wp z hz.1) (B0.trans_lt (T0.trans H))) (C0 z))
    have neg:∀p∈Dπ∩cell,-Q p≤T:=
      weighted_positive_part_on_cell (μ:=μ) (q:=fun p=>-Q p) Real.pi_pos Real.pi_pos co
        (fun z hz=>((Qreg z hz).of_le (by simp)).neg)
        (fun z hz hc hn=>((neg_le_abs _).trans (frontier z hz hc hn)).trans_lt T0)
        (fun z _=>ws.contDiffAt.of_le (by simp)) wz wp
        (fun z hz H=>by
          rw [conformalDiv_scalar_neg,law z hz.1]
          rw [show -(w z*Q z*(4*Λ*Real.exp (2*F.conformal z)+2*rotationSq μ F z))=
            w z*(-Q z)*(4*Λ*Real.exp (2*F.conformal z)+2*rotationSq μ F z) by ring]
          exact mul_pos (mul_pos (wp z hz.1) (B0.trans_lt (T0.trans H))) (C0 z))
    exact fun z hz=>⟨pos z hz,neg z hz⟩
  intro p hp le
  have hc:p∈cell:=by change l p<r p;rw [L p hp,R p hp];exact le
  have pos:Q p≤B:=by
    by_contra! h
    have E: B<(B+Q p)/2:=by linarith only [h]
    have H:Q p≤(B+Q p)/2:=(both _ E p ⟨hp,hc⟩).1
    linarith only [H,h]
  have neg:-Q p≤B:=by
    by_contra! h
    have E:B<(B-Q p)/2:=by linarith only [h]
    have H:-Q p≤(B-Q p)/2:=(both _ E p ⟨hp,hc⟩).2
    linarith only [H,h]
  exact abs_le.mpr ⟨by linarith only [neg],pos⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
