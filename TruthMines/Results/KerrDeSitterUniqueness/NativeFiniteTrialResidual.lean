/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteTrialResidualJets

/-!
# The actual four Euler--Lagrange rows at finite Hölder regularity

The smooth off-shell identity for the normalized rows is transferred
using only pointwise convergence of the genuine Fejér derivative jets
through order two. In particular, no vanishing residual of a smooth
approximant, or norm density in a big Hölder space, is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.FiniteTrialResidualJets

namespace TruthMines.Results.KerrDeSitterUniqueness.FiniteRegularTrialFields

variable {m : ℕ} {α : ℝ≥0} (F : FiniteRegularTrialFields m α)

def finiteTrialTarget (Λ J : ℝ) : TargetBackground where
  ρ := F.rho
  p := F.logAxial
  q := F.conformalLogField
  Y := F.twist J
  Λ := Λ

/-- The same literal normalized four rows, evaluated on the finite
even periodic fields. -/
def finiteRegularTrialRow (μ Λ J : ℝ) (k : Fin 4) (p : OrbitPlane) : ℝ :=
  let N := μ⁻¹^2*(F.Bx p)^2+(F.By J p)^2
  let lam := Λ*Real.exp (2*F.b p)
  ![RegularTrialFields.angularScalarRow μ 2 2 0 F.r p+
      conformalDot μ F.r F.r p-(μ⁻¹^2+1)+2*lam,
    RegularTrialFields.angularScalarRow μ 1 1 0 F.a p+
      cotY p*orbD 1 F.r p+conformalDot μ F.r F.a p-1+2*N+lam,
    RegularTrialFields.angularScalarRow μ 0 0 0 F.b p+
      cotY p*orbD 1 F.a p-μ⁻¹^2*cotX p*orbD 0 F.a p-
      cotY p*orbD 1 F.r p+conformalDot μ F.a F.a p-conformalDot μ F.r F.a p-N,
    RegularTrialFields.angularScalarRow μ 1 5 4 F.W p+
      conformalDot μ F.r F.W p-4*conformalDot μ F.a F.W p+
      (6*J+4*Real.cos p.2*F.W p)*(orbD 1 F.r p-4*orbD 1 F.a p)/Real.sin p.2] k

private theorem angularScalarRow_limit {u : ℕ → OrbitPlane → ℝ} {f : OrbitPlane → ℝ}
    {p : OrbitPlane} (h : LocalOrbitJetLimit u f p) (μ : ℝ) (i j : ℕ) (ν : ℝ) :
    Tendsto (fun n => RegularTrialFields.angularScalarRow μ i j ν (u n) p) atTop
      (𝓝 (RegularTrialFields.angularScalarRow μ i j ν f p)) := by
  exact ((((h.second 0 0).add ((h.first 0).const_mul ((i:ℝ)*cotX p))).const_mul
    (μ⁻¹^2)).add (h.second 1 1)).add ((h.first 1).const_mul ((j:ℝ)*cotY p)) |>.sub
      (h.value.const_mul ν)

/-- The normalized rows converge pointwise by the true jets of the
approximants, including the twist coefficients. -/
theorem approx_regularTrialRow (hα : 0<α) (hα₁ : α≤1) (μ Λ J : ℝ) (k : Fin 4)
    (p : OrbitPlane) :
    Tendsto (fun n => (F.smoothApprox hα hα₁ n).regularTrialRow μ Λ J k p) atTop
      (𝓝 (F.finiteRegularTrialRow μ Λ J k p)) := by
  let A := F.smoothApprox hα hα₁
  have r := LocalOrbitJetLimit.of_global (F.approx_r hα hα₁ p)
  have a := LocalOrbitJetLimit.of_global (F.approx_a hα hα₁ p)
  have b := LocalOrbitJetLimit.of_global (F.approx_b hα hα₁ p)
  have W := LocalOrbitJetLimit.of_global (F.approx_W hα hα₁ p)
  have e : Tendsto (fun n => Real.exp (-2*(A n).a p)) atTop (𝓝 (Real.exp (-2*F.a p))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (a.value.const_mul (-2))
  have X : Tendsto (fun n => (A n).Bx p) atTop (𝓝 (F.Bx p)) :=
    ((e.const_mul (1/2:ℝ)).mul_const ((Real.sin p.2)^2)).mul (W.first 0)
  have polar : Tendsto (fun n => twistRegularPolar J (A n).W p) atTop
      (𝓝 (twistRegularPolar J F.W p)) :=
    (tendsto_const_nhds.add (W.value.const_mul (4*Real.cos p.2))).add
      ((W.first 1).const_mul (Real.sin p.2))
  have Y : Tendsto (fun n => (A n).By J p) atTop (𝓝 (F.By J p)) :=
    ((e.const_mul (1/2:ℝ)).mul_const (Real.sin p.2)).mul polar
  have N : Tendsto (fun n => μ⁻¹^2*((A n).Bx p)^2+((A n).By J p)^2) atTop
      (𝓝 (μ⁻¹^2*(F.Bx p)^2+(F.By J p)^2)) :=
    ((X.pow 2).const_mul (μ⁻¹^2)).add (Y.pow 2)
  have lam : Tendsto (fun n => Λ*Real.exp (2*(A n).b p)) atTop
      (𝓝 (Λ*Real.exp (2*F.b p))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (b.value.const_mul 2)).const_mul Λ
  fin_cases k
  · exact (((angularScalarRow_limit r μ 2 2 0).add (r.dot_limit μ r)).sub
      tendsto_const_nhds).add (lam.const_mul 2)
  · exact (((((angularScalarRow_limit a μ 1 1 0).add ((r.first 1).const_mul (cotY p))).add
      (r.dot_limit μ a)).sub tendsto_const_nhds).add (N.const_mul 2)).add lam
  · exact ((((((angularScalarRow_limit b μ 0 0 0).add ((a.first 1).const_mul (cotY p))).sub
      ((a.first 0).const_mul (μ⁻¹^2*cotX p))).sub ((r.first 1).const_mul (cotY p))).add
      (a.dot_limit μ a)).sub (r.dot_limit μ a)).sub N
  · exact (((angularScalarRow_limit W μ 1 5 4).add (r.dot_limit μ W)).sub
      ((a.dot_limit μ W).const_mul 4)).add
      (((tendsto_const_nhds.add (W.value.const_mul (4*Real.cos p.2))).mul
        ((r.first 1).sub ((a.first 1).const_mul 4))).div_const (Real.sin p.2))

private theorem smooth_routhian_rows (A : RegularTrialFields) (μ Λ J : ℝ)
    {p : OrbitPlane} (hp : p∈Exterior) :
    routhianELk μ Λ A.rho A.conformalLogField A.routhianTargetLog p =
      -(A.rho p*A.regularTrialRow μ Λ J 0 p) ∧
    routhianELu μ Λ A.rho A.conformalLogField A.routhianTargetLog (A.twist J) p =
      A.rho p*A.regularTrialRow μ Λ J 1 p ∧
    routhianELY μ A.rho A.routhianTargetLog (A.twist J) p =
      Real.exp (-2*A.logAxial p)*(((1/2:ℝ)*A.rho p*Real.exp (-2*A.a p)*
        (Real.sin p.2)^2)*A.regularTrialRow μ Λ J 3 p) ∧
    routhianConstraintC μ Λ A.conformalLogField A.routhianTargetLog (A.twist J) p =
      A.regularTrialRow μ Λ J 2 p+A.regularTrialRow μ Λ J 1 p := by
  have ρs : ContDiffAt ℝ ∞ (A.trialTarget Λ J).ρ p := A.rho_smooth.contDiffAt
  have ps : ContDiffAt ℝ ∞ (A.trialTarget Λ J).p p :=
    A.logAxial_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have qs : ContDiffAt ℝ ∞ (A.trialTarget Λ J).q p :=
    A.conformalLogField_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have Ys : ContDiffAt ℝ ∞ (A.trialTarget Λ J).Y p := (A.twist_smooth J).contDiffAt
  have h := routhian_residual_values μ (A.trialTarget Λ J) ρs ps qs Ys
  have h' := A.trialTarget_rawResidual μ Λ J hp
  exact ⟨h.1.trans (congrArg Neg.neg h'.1),h.2.1.trans h'.2.1,
    h.2.2.1.trans (congrArg (fun v => Real.exp (-2*A.logAxial p)*v) h'.2.2.2),
    h.2.2.2.trans h'.2.2.1⟩

/-- The exact Routhian Euler--Lagrange identities on finite Hölder trial
fields, without any assumed residual equations. -/
theorem finite_routhian_rows (hα : 0<α) (hα₁ : α≤1) (μ Λ J : ℝ)
    {p : OrbitPlane} (hp : p∈Exterior) :
    routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p =
      -(F.rho p*F.finiteRegularTrialRow μ Λ J 0 p) ∧
    routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p =
      F.rho p*F.finiteRegularTrialRow μ Λ J 1 p ∧
    routhianELY μ F.rho F.routhianTargetLog (F.twist J) p =
      Real.exp (-2*F.logAxial p)*(((1/2:ℝ)*F.rho p*Real.exp (-2*F.a p)*
        (Real.sin p.2)^2)*F.finiteRegularTrialRow μ Λ J 3 p) ∧
    routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p =
      F.finiteRegularTrialRow μ Λ J 2 p+F.finiteRegularTrialRow μ Λ J 1 p := by
  let A := F.smoothApprox hα hα₁
  have ρ := LocalOrbitJetLimit.of_global (F.approx_rho hα hα₁ p)
  have ax := LocalOrbitJetLimit.of_global (F.approx_axial hα hα₁ p)
  have a := LocalOrbitJetLimit.of_global (F.approx_a hα hα₁ p)
  have b := LocalOrbitJetLimit.of_global (F.approx_b hα hα₁ p)
  have Y := LocalOrbitJetLimit.of_global (F.approx_twist hα hα₁ J p)
  have l : LocalOrbitJetLimit (fun n => (A n).logAxial) F.logAxial p :=
    ax.log (fun n => ((A n).axial_pos hp).ne') (F.axial_pos hp).ne'
  have k : LocalOrbitJetLimit (fun n => (A n).conformalLogField) F.conformalLogField p := l.add b
  have u : LocalOrbitJetLimit (fun n => (A n).routhianTargetLog) F.routhianTargetLog p := l.scale 2
  have w : LocalOrbitJetLimit
      (fun n q => (A n).rho q*Real.exp (-(2*(A n).routhianTargetLog q)))
      (fun q => F.rho q*Real.exp (-(2*F.routhianTargetLog q))) p := by
    simpa only [neg_mul] using ρ.mul ((u.scale (-2)).exp)
  have E : Tendsto (fun n => Real.exp (2*(A n).conformalLogField p-(A n).routhianTargetLog p))
      atTop (𝓝 (Real.exp (2*F.conformalLogField p-F.routhianTargetLog p))) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((k.value.const_mul 2).sub u.value)
  have E' : Tendsto (fun n => Real.exp (-(2*(A n).routhianTargetLog p))) atTop
      (𝓝 (Real.exp (-(2*F.routhianTargetLog p)))) := by
    simpa only [neg_mul] using (u.scale (-2)).exp.value
  have eA := (a.scale (-2)).exp.value
  have eL := (l.scale (-2)).exp.value
  have row (i : Fin 4) := F.approx_regularTrialRow hα hα₁ μ Λ J i p
  have h0 : Tendsto (fun n => routhianELk μ Λ (A n).rho (A n).conformalLogField
      (A n).routhianTargetLog p) atTop
      (𝓝 (routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p)) :=
    (ρ.lap_limit μ).neg.sub ((ρ.value.const_mul (2*Λ)).mul E)
  have h1 : Tendsto (fun n => routhianELu μ Λ (A n).rho (A n).conformalLogField
      (A n).routhianTargetLog ((A n).twist J) p) atTop
      (𝓝 (routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p)) :=
    (((ρ.div_limit μ u).const_mul (1/2:ℝ)).add ((ρ.value.const_mul Λ).mul E)).add
      (((ρ.value.const_mul (1/2:ℝ)).mul E').mul (Y.dot_limit μ Y))
  have h2 : Tendsto (fun n => routhianELY μ (A n).rho (A n).routhianTargetLog ((A n).twist J) p)
      atTop (𝓝 (routhianELY μ F.rho F.routhianTargetLog (F.twist J) p)) :=
    (w.div_limit μ Y).const_mul (1/2:ℝ)
  have h3 : Tendsto (fun n => routhianConstraintC μ Λ (A n).conformalLogField
      (A n).routhianTargetLog ((A n).twist J) p) atTop
      (𝓝 (routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p)) :=
    ((k.lap_limit μ).add (E.const_mul Λ)).add
      (((u.dot_limit μ u).add (E'.mul (Y.dot_limit μ Y))).const_mul (1/4:ℝ))
  have hA (n : ℕ) := smooth_routhian_rows (A n) μ Λ J hp
  have x0 := (ρ.value.mul (row 0)).neg
  have x1 := ρ.value.mul (row 1)
  have x2 := eL.mul ((((ρ.value.const_mul (1/2:ℝ)).mul eA).mul_const ((Real.sin p.2)^2)).mul
    (row 3))
  have x3 := (row 2).add (row 1)
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [fun n => (hA n).1] at h0
    exact tendsto_nhds_unique h0 x0
  · simp_rw [fun n => (hA n).2.1] at h1
    exact tendsto_nhds_unique h1 x1
  · simp_rw [fun n => (hA n).2.2.1] at h2
    exact tendsto_nhds_unique h2 x2
  · simp_rw [fun n => (hA n).2.2.2] at h3
    exact tendsto_nhds_unique h3 x3

end TruthMines.Results.KerrDeSitterUniqueness.FiniteRegularTrialFields
end
