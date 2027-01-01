/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintNoether
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularTrialResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingConstraintJetsNoether
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus

/-! # Local two-jet limits at ordinary polar points

The log-axial field is only regular away from the poles. The finite
Fejér construction gives global two-jet limits of the nonlogarithmic
fields; the local form below transfers the logarithm, conformal
coefficients and the actual divergence at each exterior point. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology ContDiff NNReal

open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.FiniteTrialResidualJets

/-- Local version of the actual uniform-jet consequence. This is needed
for logarithms of the axial radius, which vanish at the axes. -/
structure LocalOrbitJetLimit (u : ℕ → OrbitPlane → ℝ) (f : OrbitPlane → ℝ)
    (p : OrbitPlane) : Prop where
  regular : ∀ n, ContDiffAt ℝ 2 (u n) p
  limit_regular : ContDiffAt ℝ 2 f p
  value : Tendsto (fun n => u n p) atTop (𝓝 (f p))
  first : ∀ i, Tendsto (fun n => orbD i (u n) p) atTop (𝓝 (orbD i f p))
  second : ∀ i j, Tendsto (fun n => orbD i (orbD j (u n)) p) atTop (𝓝 (orbD i (orbD j f) p))

namespace LocalOrbitJetLimit

variable {u v : ℕ → OrbitPlane → ℝ} {f g : OrbitPlane → ℝ} {p : OrbitPlane}

theorem of_global (h : OrbitJetLimit u f p) : LocalOrbitJetLimit u f p :=
  ⟨fun n => (h.regular n).contDiffAt, h.limit_regular.contDiffAt, h.value,h.first,h.second⟩

theorem fixed (hf : ContDiffAt ℝ 2 f p) : LocalOrbitJetLimit (fun _ => f) f p :=
  ⟨fun _ => hf,hf,tendsto_const_nhds,fun _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds⟩

private theorem deriv_diff (hf : ContDiffAt ℝ 2 f p) (j : OrbitSlot) :
    DifferentiableAt ℝ (orbD j f) p :=
  (directional_contDiffAt (n:=1) (planarBasis j) hf).differentiableAt (by norm_num)

private theorem local_add_second (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p)
    (i j : OrbitSlot) :
    orbD i (orbD j (fun z => f z+g z)) p = orbD i (orbD j f) p+orbD i (orbD j g) p := by
  have e : orbD j (fun z => f z+g z) =ᶠ[𝓝 p] fun z => orbD j f z+orbD j g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hz hz'
    exact orbD_add_at (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num)) j
  rw [show orbD i (orbD j (fun z => f z+g z)) p =
      orbD i (fun z => orbD j f z+orbD j g z) p from directional_congr (planarBasis i) e]
  exact orbD_add_at (deriv_diff hf j) (deriv_diff hg j) i

private theorem local_mul_second (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p)
    (i j : OrbitSlot) :
    orbD i (orbD j (fun z => f z*g z)) p =
      orbD i (orbD j f) p*g p+orbD j f p*orbD i g p+
        (orbD i f p*orbD j g p+f p*orbD i (orbD j g) p) := by
  have e : orbD j (fun z => f z*g z) =ᶠ[𝓝 p]
      fun z => orbD j f z*g z+f z*orbD j g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hz hz'
    exact orbD_mul_at (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num)) j
  rw [show orbD i (orbD j (fun z => f z*g z)) p =
      orbD i (fun z => orbD j f z*g z+f z*orbD j g z) p from directional_congr (planarBasis i) e]
  have df:=hf.differentiableAt (by norm_num)
  have dg:=hg.differentiableAt (by norm_num)
  have dF:=deriv_diff hf j
  have dG:=deriv_diff hg j
  have H := orbD_add_at (dF.mul dg) (df.mul dG) i
  change orbD i (fun q => orbD j f q*g q+f q*orbD j g q) p =
    orbD i (fun q => orbD j f q*g q) p+orbD i (fun q => f q*orbD j g q) p at H
  rw [H,orbD_mul_at dF dg i,orbD_mul_at df dG i]

private theorem local_exp_first (hf : DifferentiableAt ℝ f p) (i : OrbitSlot) :
    orbD i (fun z => Real.exp (f z)) p = Real.exp (f p)*orbD i f p := by
  change fderiv ℝ (fun z => Real.exp (f z)) p (planarBasis i) = _
  rw [hf.hasFDerivAt.exp.fderiv]
  rfl

private theorem local_exp_second (hf : ContDiffAt ℝ 2 f p) (i j : OrbitSlot) :
    orbD i (orbD j (fun z => Real.exp (f z))) p =
      (Real.exp (f p)*orbD i f p)*orbD j f p+
        Real.exp (f p)*orbD i (orbD j f) p := by
  have e : orbD j (fun z => Real.exp (f z)) =ᶠ[𝓝 p]
      fun z => Real.exp (f z)*orbD j f z := by
    filter_upwards [hf.eventually (by norm_num)] with z hz
    exact local_exp_first (hz.differentiableAt (by norm_num)) j
  rw [show orbD i (orbD j (fun z => Real.exp (f z))) p =
      orbD i (fun z => Real.exp (f z)*orbD j f z) p from directional_congr (planarBasis i) e,
    orbD_mul_at (hf.differentiableAt (by norm_num)).exp (deriv_diff hf j) i,
    local_exp_first (hf.differentiableAt (by norm_num)) i]

private theorem local_log_second (hf : ContDiffAt ℝ 2 f p) (hn : f p ≠ 0)
    (i j : OrbitSlot) :
    orbD i (orbD j (fun z => Real.log (f z))) p =
      (orbD i (orbD j f) p*f p-orbD j f p*orbD i f p)/(f p)^2 := by
  have e : orbD j (fun z => Real.log (f z)) =ᶠ[𝓝 p] fun z => orbD j f z/f z := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually_ne hn] with z hz hz'
    exact orbD_log_at (hz.differentiableAt (by norm_num)) hz' j
  rw [show orbD i (orbD j (fun z => Real.log (f z))) p =
      orbD i (fun z => orbD j f z/f z) p from directional_congr (planarBasis i) e]
  exact orbD_div_at (deriv_diff hf j) (hf.differentiableAt (by norm_num)) hn i

theorem add (h : LocalOrbitJetLimit u f p) (k : LocalOrbitJetLimit v g p) :
    LocalOrbitJetLimit (fun n z => u n z+v n z) (fun z => f z+g z) p := by
  refine ⟨fun n => (h.regular n).add (k.regular n),h.limit_regular.add k.limit_regular,
    h.value.add k.value,?_,?_⟩
  · intro i
    have e (n : ℕ) := orbD_add_at ((h.regular n).differentiableAt (by norm_num))
      ((k.regular n).differentiableAt (by norm_num)) i
    simp_rw [e]
    rw [orbD_add_at (h.limit_regular.differentiableAt (by norm_num))
      (k.limit_regular.differentiableAt (by norm_num)) i]
    exact (h.first i).add (k.first i)
  · intro i j
    simp_rw [fun n => local_add_second (h.regular n) (k.regular n) i j]
    rw [local_add_second h.limit_regular k.limit_regular i j]
    exact (h.second i j).add (k.second i j)

theorem mul (h : LocalOrbitJetLimit u f p) (k : LocalOrbitJetLimit v g p) :
    LocalOrbitJetLimit (fun n z => u n z*v n z) (fun z => f z*g z) p := by
  refine ⟨fun n => (h.regular n).mul (k.regular n),h.limit_regular.mul k.limit_regular,
    h.value.mul k.value,?_,?_⟩
  · intro i
    have e (n : ℕ) := orbD_mul_at ((h.regular n).differentiableAt (by norm_num))
      ((k.regular n).differentiableAt (by norm_num)) i
    simp_rw [e]
    rw [orbD_mul_at (h.limit_regular.differentiableAt (by norm_num))
      (k.limit_regular.differentiableAt (by norm_num)) i]
    exact ((h.first i).mul k.value).add (h.value.mul (k.first i))
  · intro i j
    have e (n : ℕ) := local_mul_second (h.regular n) (k.regular n) i j
    simp_rw [e]
    rw [local_mul_second h.limit_regular k.limit_regular i j]
    exact (((h.second i j).mul k.value).add ((h.first j).mul (k.first i))).add
      (((h.first i).mul (k.first j)).add (h.value.mul (k.second i j)))

theorem exp (h : LocalOrbitJetLimit u f p) :
    LocalOrbitJetLimit (fun n z => Real.exp (u n z)) (fun z => Real.exp (f z)) p := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp h.value
  refine ⟨fun n => (h.regular n).exp,h.limit_regular.exp,he,?_,?_⟩
  · intro i
    have e (n : ℕ) := local_exp_first ((h.regular n).differentiableAt (by norm_num)) i
    simp_rw [e]
    rw [local_exp_first (h.limit_regular.differentiableAt (by norm_num)) i]
    exact he.mul (h.first i)
  · intro i j
    have e (n : ℕ) := local_exp_second (h.regular n) i j
    simp_rw [e]
    rw [local_exp_second h.limit_regular i j]
    exact ((he.mul (h.first i)).mul (h.first j)).add (he.mul (h.second i j))

theorem log (h : LocalOrbitJetLimit u f p) (hn : ∀ n, u n p ≠ 0) (hf : f p ≠ 0) :
    LocalOrbitJetLimit (fun n z => Real.log (u n z)) (fun z => Real.log (f z)) p := by
  refine ⟨fun n => (h.regular n).log (hn n),h.limit_regular.log hf,
    (Real.continuousAt_log hf).tendsto.comp h.value,?_,?_⟩
  · intro i
    have e (n : ℕ) := orbD_log_at ((h.regular n).differentiableAt (by norm_num)) (hn n) i
    simp_rw [e]
    rw [orbD_log_at (h.limit_regular.differentiableAt (by norm_num)) hf i]
    exact (h.first i).div h.value hf
  · intro i j
    have e (n : ℕ) := local_log_second (h.regular n) (hn n) i j
    simp_rw [e]
    rw [local_log_second h.limit_regular hf i j]
    exact (((h.second i j).mul h.value).sub ((h.first j).mul (h.first i))).div
      (h.value.pow 2) (pow_ne_zero 2 hf)

theorem scale (c : ℝ) (h : LocalOrbitJetLimit u f p) :
    LocalOrbitJetLimit (fun n z => c*u n z) (fun z => c*f z) p :=
  (fixed (f:=fun _ => c) contDiffAt_const).mul h

theorem lap_limit (μ : ℝ) (h : LocalOrbitJetLimit u f p) :
    Tendsto (fun n => conformalLaplacian μ (u n) p) atTop (𝓝 (conformalLaplacian μ f p)) :=
  ((h.second 0 0).const_mul (μ⁻¹^2)).add (h.second 1 1)

theorem dot_limit (μ : ℝ) (h : LocalOrbitJetLimit u f p) (k : LocalOrbitJetLimit v g p) :
    Tendsto (fun n => conformalDot μ (u n) (v n) p) atTop (𝓝 (conformalDot μ f g p)) :=
  (((h.first 0).mul (k.first 0)).const_mul (μ⁻¹^2)).add ((h.first 1).mul (k.first 1))

theorem div_limit (μ : ℝ) (h : LocalOrbitJetLimit u f p) (k : LocalOrbitJetLimit v g p) :
    Tendsto (fun n => conformalDiv μ (u n) (v n) p) atTop (𝓝 (conformalDiv μ f g p)) := by
  have e (n : ℕ) := AreaMetric.div_expand μ ((h.regular n).differentiableAt (by norm_num)) (k.regular n)
  simp_rw [e]
  rw [AreaMetric.div_expand μ (h.limit_regular.differentiableAt (by norm_num)) k.limit_regular]
  exact (h.value.mul (k.lap_limit μ)).add (h.dot_limit μ k)

end LocalOrbitJetLimit

end TruthMines.Results.KerrDeSitterUniqueness.FiniteTrialResidualJets
end
