/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintPropagation
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerPolynomials
import TruthMines.Results.KerrDeSitterUniqueness.HorizonDragging
import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicCompact

/-! # Pointwise finite jets of the actual Fejér approximants

The genuine big Hölder approximants from the angular Schauder theorem
converge in their uniform derivative jets. This supplies the pointwise
zero-, first- and second-derivative limits used for the nonlinear
regularized constraint. It does not assert norm density in big Hölder
spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

/-- Finite-order differentiation of the actual orbital derivative. -/
theorem orbD_contDiff_succ {k : ℕ} {f : OrbitPlane → ℝ}
    (h : ContDiff ℝ (k+1) f) (i : OrbitSlot) : ContDiff ℝ k (orbD i f) :=
  (h.fderiv_right (m := k) (by exact_mod_cast (Nat.le_refl (k+1)))).clm_apply contDiff_const

theorem orbD_add_at {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : OrbitSlot) :
    orbD i (fun z => f z+g z) p = orbD i f p + orbD i g p := by
  change fderiv ℝ (f+g) p (planarBasis i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

private theorem orbD_exp_at {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (i : OrbitSlot) :
    orbD i (fun z => Real.exp (f z)) p = Real.exp (f p)*orbD i f p := by
  change fderiv ℝ (fun z => Real.exp (f z)) p (planarBasis i) = _
  rw [hf.hasFDerivAt.exp.fderiv]
  rfl

/-- The logarithmic derivative at a nonzero axial value. -/
theorem orbD_log_at {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hn : f p ≠ 0) (i : OrbitSlot) :
    orbD i (fun z => Real.log (f z)) p = orbD i f p / f p := by
  change fderiv ℝ (fun z => Real.log (f z)) p (planarBasis i) = _
  rw [(hf.hasFDerivAt.log hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem orbD_second_eq {f : OrbitPlane → ℝ} (hf : ContDiff ℝ 2 f)
    (p : OrbitPlane) (i j : OrbitSlot) :
    orbD i (orbD j f) p = iteratedFDeriv ℝ 2 f p ![planarBasis i,planarBasis j] := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : orbD j f = (ContinuousLinearMap.apply ℝ ℝ (planarBasis j)) ∘ fderiv ℝ f := rfl
  unfold orbD
  change fderiv ℝ (orbD j f) p (planarBasis i) = _
  rw [he,((ContinuousLinearMap.apply ℝ ℝ (planarBasis j)).hasFDerivAt.comp p
    ((hD.differentiable (by simp) p).hasFDerivAt)).fderiv,iteratedFDeriv_two_apply]
  rfl

private theorem orbD_second_add {f g : OrbitPlane → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (p : OrbitPlane) (i j : OrbitSlot) :
    orbD i (orbD j (fun z => f z+g z)) p = orbD i (orbD j f) p + orbD i (orbD j g) p := by
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  rw [funext fun q => orbD_add_at (df q) (dg q) j]
  exact orbD_add_at ((orbD_contDiff_succ (k := 1) hf j).differentiable (by simp) p)
    ((orbD_contDiff_succ (k := 1) hg j).differentiable (by simp) p) i

private theorem orbD_second_mul {f g : OrbitPlane → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (p : OrbitPlane) (i j : OrbitSlot) :
    orbD i (orbD j (fun z => f z*g z)) p =
      orbD i (orbD j f) p*g p + orbD j f p*orbD i g p +
        (orbD i f p*orbD j g p + f p*orbD i (orbD j g) p) := by
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have dF := (orbD_contDiff_succ (k := 1) hf j).differentiable (by simp)
  have dG := (orbD_contDiff_succ (k := 1) hg j).differentiable (by simp)
  rw [funext fun q => orbD_mul_at (df q) (dg q) j]
  have H := orbD_add_at ((dF p).mul (dg p)) ((df p).mul (dG p)) i
  change orbD i (fun q => orbD j f q*g q+f q*orbD j g q) p =
    orbD i (fun q => orbD j f q*g q) p + orbD i (fun q => f q*orbD j g q) p at H
  rw [H,orbD_mul_at (dF p) (dg p) i,orbD_mul_at (df p) (dG p) i]

private theorem orbD_second_exp {f : OrbitPlane → ℝ} (hf : ContDiff ℝ 2 f)
    (p : OrbitPlane) (i j : OrbitSlot) :
    orbD i (orbD j (fun z => Real.exp (f z))) p =
      (Real.exp (f p)*orbD i f p)*orbD j f p +
        Real.exp (f p)*orbD i (orbD j f) p := by
  have df := hf.differentiable (by norm_num)
  rw [funext fun q => orbD_exp_at (df q) j,
    orbD_mul_at (df p).exp
      ((orbD_contDiff_succ (k := 1) hf j).differentiable (by simp) p) i,
    orbD_exp_at (df p) i]

/-- A pointwise convergence assertion for actual function values and
orbital derivatives through order two, with genuine C² regularity. -/
structure OrbitJetLimit (u : ℕ → OrbitPlane → ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) : Prop where
  regular : ∀ n, ContDiff ℝ 2 (u n)
  limit_regular : ContDiff ℝ 2 f
  value : Tendsto (fun n => u n p) atTop (𝓝 (f p))
  first : ∀ i, Tendsto (fun n => orbD i (u n) p) atTop (𝓝 (orbD i f p))
  second : ∀ i j, Tendsto (fun n => orbD i (orbD j (u n)) p) atTop (𝓝 (orbD i (orbD j f) p))

namespace OrbitJetLimit

variable {u v : ℕ → OrbitPlane → ℝ} {f g : OrbitPlane → ℝ} {p : OrbitPlane}

theorem fixed (hf : ContDiff ℝ 2 f) : OrbitJetLimit (fun _ => f) f p :=
  ⟨fun _ => hf,hf,tendsto_const_nhds,fun _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds⟩

theorem add (h : OrbitJetLimit u f p) (k : OrbitJetLimit v g p) :
    OrbitJetLimit (fun n z => u n z+v n z) (fun z => f z+g z) p := by
  refine ⟨fun n => (h.regular n).add (k.regular n),h.limit_regular.add k.limit_regular,
    h.value.add k.value,?_,?_⟩
  · intro i
    have E (n : ℕ) := orbD_add_at ((h.regular n).differentiable (by norm_num) p)
      ((k.regular n).differentiable (by norm_num) p) i
    simp_rw [E]
    rw [orbD_add_at (h.limit_regular.differentiable (by norm_num) p)
      (k.limit_regular.differentiable (by norm_num) p) i]
    exact (h.first i).add (k.first i)
  · intro i j
    have E (n : ℕ) := orbD_second_add (h.regular n) (k.regular n) p i j
    simp_rw [E]
    rw [orbD_second_add h.limit_regular k.limit_regular p i j]
    exact (h.second i j).add (k.second i j)

theorem mul (h : OrbitJetLimit u f p) (k : OrbitJetLimit v g p) :
    OrbitJetLimit (fun n z => u n z*v n z) (fun z => f z*g z) p := by
  refine ⟨fun n => (h.regular n).mul (k.regular n),h.limit_regular.mul k.limit_regular,
    h.value.mul k.value,?_,?_⟩
  · intro i
    have he (n : ℕ) := orbD_mul_at ((h.regular n).differentiable (by norm_num) p)
      ((k.regular n).differentiable (by norm_num) p) i
    simp_rw [he]
    rw [orbD_mul_at (h.limit_regular.differentiable (by norm_num) p)
      (k.limit_regular.differentiable (by norm_num) p) i]
    exact ((h.first i).mul k.value).add (h.value.mul (k.first i))
  · intro i j
    have he (n : ℕ) := orbD_second_mul (h.regular n) (k.regular n) p i j
    simp_rw [he]
    rw [orbD_second_mul h.limit_regular k.limit_regular p i j]
    exact (((h.second i j).mul k.value).add ((h.first j).mul (k.first i))).add
      (((h.first i).mul (k.first j)).add (h.value.mul (k.second i j)))

theorem exp (h : OrbitJetLimit u f p) :
    OrbitJetLimit (fun n z => Real.exp (u n z)) (fun z => Real.exp (f z)) p := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp h.value
  refine ⟨fun n => (h.regular n).exp,h.limit_regular.exp,he,?_,?_⟩
  · intro i
    have E (n : ℕ) := orbD_exp_at ((h.regular n).differentiable (by norm_num) p) i
    simp_rw [E]
    rw [orbD_exp_at (h.limit_regular.differentiable (by norm_num) p) i]
    exact he.mul (h.first i)
  · intro i j
    have E (n : ℕ) := orbD_second_exp (h.regular n) p i j
    simp_rw [E]
    rw [orbD_second_exp h.limit_regular p i j]
    exact ((he.mul (h.first i)).mul (h.first j)).add (he.mul (h.second i j))

end OrbitJetLimit

variable {m : ℕ} {α : ℝ≥0}

private theorem fejer_eval (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 (m+2) α) (n : Fin (m+2+1)) (p : OrbitPlane) (e : Fin n.val → OrbitPlane) :
    Tendsto (fun k => iteratedFDeriv ℝ n.val
      (fejerPolynomial hα hα₁ k u : OrbitPlane→ℝ) p e) atTop
      (𝓝 (iteratedFDeriv ℝ n.val (u : OrbitPlane→ℝ) p e)) := by
  have hh := (continuous_eval_const p).continuousAt.tendsto.comp
    (fejerPolynomial_uniform_jets hα hα₁ u n)
  have hhh := (continuous_eval_const e).continuousAt.tendsto.comp hh
  change Tendsto (fun k => (fejerPolynomial hα hα₁ k u).val.val.1 n p e)
    atTop (𝓝 (u.val.val.1 n p e)) at hhh
  simpa only [← BoundedHolder.iteratedFDeriv_eq_jet,EvenPeriodic2.coe_val] using hhh

/-- Genuine finite derivatives of the smooth Fejér approximants converge
to the finite derivatives of the given actual even Hölder function. -/
theorem fejer_orbitJetLimit (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 (m+2) α) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (fejerPolynomial hα hα₁ n u : OrbitPlane→ℝ)) u p := by
  have hc (n : ℕ) : ContDiff ℝ 2 (fejerPolynomial hα hα₁ n u : OrbitPlane→ℝ) :=
    (fejerPolynomial_mem hα hα₁ n u).contDiff.of_le (by simp)
  have hv : ContDiff ℝ 2 (u : OrbitPlane→ℝ) :=
    u.contDiff.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  refine ⟨hc,hv,?_,?_,?_⟩
  · exact tendsto_eval_of_tendsto_jet0 (fejerPolynomial_uniform_jets hα hα₁ u 0) p
  · intro i
    simpa only [iteratedFDeriv_one_apply,orbD] using
      fejer_eval hα hα₁ u ⟨1,by omega⟩ p (fun _ => planarBasis i)
  · intro i j
    have he (n : ℕ) := orbD_second_eq (hc n) p i j
    simpa only [← he, ← orbD_second_eq hv p i j] using
      fejer_eval hα hα₁ u ⟨2,by omega⟩ p ![planarBasis i,planarBasis j]

end TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
end
