module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceIdentification
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricTubeKernel
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-! # Uniform bounds including the simultaneous horizon/axis corners

Only the logarithmic slopes can blow up. Their two simple poles occur on
different pairs of rods, so one bounds each separately after multiplying
by the distance to the nearest edge, not by the product of the distances. -/
@[expose] public section
noncomputable section
open Complex Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge Radial
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

private def envelope (l M a : ℝ) (p : ℝ×ℝ) : ℝ :=
  1+|slope l M a p.1|+|angularSlope l a p.2|+Real.sqrt (l*sig a p.1 p.2) +
    Real.sqrt (dr l M a p.1*polRoot l a p.2/kdsXi (3*l) a)

theorem exterior_bounds (l M a rp rc D K Q : ℝ) (hl : 0≤l) (hM : 0≤M)
    (D0 : 0≤D) (K0 : 0≤K) (Q0 : 0≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc rp rc, ∀u∈Icc (-1:ℝ) 1, ∀t : ℝ,
      0<r → u^2<1 → 0<delta l M a r → 0≤t → t≤D → t≤K*dr l M a r → t≤Q*polRoot l a u →
      Real.sqrt (dr l M a r*polRoot l a u/kdsXi (3*l) a)≤C ∧
      10*t*Real.sqrt (physicalEnergy l M a r u)≤C := by
  have con : Continuous (envelope l M a) := by
    unfold envelope Radial.slope angularSlope sig kdsSigma dr delta polRoot Background.angular;fun_prop
  have compact : IsCompact (Icc rp rc ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩:=compact.bddAbove_image con.continuousOn
  let b:=max B 0
  refine ⟨b+10*(K+Q+D)*b,by dsimp [b]; positivity,?_⟩
  intro r rr u uu t r0 u1 hd t0 tD tk tq
  have upper : envelope l M a (r,u)≤b:= (hB ⟨(r,u),⟨rr,uu⟩,rfl⟩).trans (le_max_left _ _)
  have b0 : 0≤b:=le_max_right _ _
  have sk:=Real.sqrt_nonneg (l*sig a r u)
  have wt:=Real.sqrt_nonneg (dr l M a r*polRoot l a u/kdsXi (3*l) a)
  dsimp only [envelope] at upper
  have sp : |slope l M a r|≤b:=by linarith [abs_nonneg (angularSlope l a u)]
  have ap : |angularSlope l a u|≤b:=by linarith [abs_nonneg (slope l M a r)]
  have sb : Real.sqrt (l*sig a r u)≤b:=by linarith [abs_nonneg (slope l M a r),abs_nonneg (angularSlope l a u)]
  have wb : Real.sqrt (dr l M a r*polRoot l a u/kdsXi (3*l) a)≤b:=by
    linarith [abs_nonneg (slope l M a r),abs_nonneg (angularSlope l a u)]
  have kp : 0<dr l M a r:=Real.sqrt_pos.mpr hd
  have q0 : 0<polRoot l a u:=Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr u1)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hl (sq_nonneg _)) (sq_nonneg _))))
  have sx : t*|xLog l M a r|≤K*b := by
    rw [xLog,abs_div,abs_of_pos (show 0<4*dr l M a r by positivity),←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul tk sp (abs_nonneg _) (mul_nonneg K0 kp.le),mul_nonneg (mul_nonneg K0 b0) kp.le]
  have sy : t*|yLog l a u|≤Q*b := by
    rw [yLog,abs_div,abs_of_pos (show 0<4*polRoot l a u by positivity),←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul tq ap (abs_nonneg _) (mul_nonneg Q0 q0.le),mul_nonneg (mul_nonneg Q0 b0) q0.le]
  have sig0 : 0≤l*sig a r u:=mul_nonneg hl (kdsSigma_pos (a:=a) (p:=(r,u)) r0).le
  have logeq : physicalL l M a r u=⟨xLog l M a r,yLog l a u⟩ := by
    apply Complex.ext
    · rfl
    · dsimp [physicalL,yLog];rw [polRoot_eq u1];unfold angularSlope;ring
  have e : Real.sqrt (physicalEnergy l M a r u)≤ |xLog l M a r|+|yLog l a u|+Real.sqrt (l*sig a r u) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [physicalEnergy,logeq,Complex.normSq_apply]
    dsimp only
    nlinarith only [Real.sq_sqrt sig0,sq_abs (xLog l M a r),sq_abs (yLog l a u),
      mul_nonneg (abs_nonneg (xLog l M a r)) (abs_nonneg (yLog l a u)),
      mul_nonneg (abs_nonneg (xLog l M a r)) sk, mul_nonneg (abs_nonneg (yLog l a u)) sk]
  constructor
  · exact wb.trans (le_add_of_nonneg_right (by positivity))
  · nlinarith only [mul_le_mul_of_nonneg_left e t0,sx,sy,mul_le_mul tD sb sk D0,b0]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
