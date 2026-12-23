module

public import TruthMines.ThermalPressure.Blocks

/-!
# An information bound on joint readouts of a thermal purification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
open TruthMines.Core TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- A positive test normalized under the product of the marginals gives
a lower bound on the mutual information of a joint law. -/
theorem log_test {J : Law (X × Y)} {p : Law X} {q : Law Y}
    (h₁ : J.observe Prod.fst = p) (h₂ : J.observe Prod.snd = q)
    (M : X → Y → ℝ) (hM : ∀ x y, 0 < M x y)
    (h : ∑ x, ∑ y, p.w x * q.w y * M x y ≤ 1) :
    J.mean (fun xy => Real.log (M xy.1 xy.2)) ≤ classicalMutualInformation J := by
  subst p q
  let μ := J.observe Prod.fst
  let ν := J.observe Prod.snd
  let f (xy : X × Y) := μ.w xy.1 * ν.w xy.2 * M xy.1 xy.2
  have hp (xy : X × Y) (hx : 0 < J.w xy) : 0 < μ.w xy.1 :=
    J.cell_pos Prod.fst hx
  have hq (xy : X × Y) (hx : 0 < J.w xy) : 0 < ν.w xy.2 :=
    J.cell_pos Prod.snd hx
  have hg := J.gibbs f (fun xy => mul_nonneg (mul_nonneg (μ.nonneg _) (ν.nonneg _))
      (hM _ _).le) (by rw [Fintype.sum_prod_type]; exact h)
      (fun xy hx => mul_pos (mul_pos (hp xy hx) (hq xy hx)) (hM _ _))
  have he : J.mean (fun xy => -Real.log (f xy)) =
      μ.entropy + ν.entropy - J.mean (fun xy => Real.log (M xy.1 xy.2)) := by
    unfold Law.entropy μ ν
    rw [J.mean_observe, J.mean_observe, ← J.add, ← J.sub]
    refine J.congr fun xy hx => ?_
    change -Real.log (μ.w xy.1 * ν.w xy.2 * M xy.1 xy.2) =
      -Real.log (μ.w xy.1) + -Real.log (ν.w xy.2) - Real.log (M xy.1 xy.2)
    rw [Real.log_mul (mul_pos (hp xy hx) (hq xy hx)).ne' (hM _ _).ne',
      Real.log_mul (hp xy hx).ne' (hq xy hx).ne']
    ring
  rw [he] at hg
  exact le_sub_comm.mp hg

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

/-- Joint outcome law on the two factors of the purified thermal state. -/
def jointLaw : Law (X × X) := by
  classical
  exact conditionalJoint (R.marginal E) (fun x => (R.povm E).outcomeLaw (R.posterior E x))

theorem joint_entry (x y : X) :
    (R.jointLaw E).w (x,y) =
    (∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
      conj (R.matrix (E.op y) i j))).re := by
  classical
  change (R.marginal E).w x * ((R.matrix (E.op y) * (R.posterior E x).mat).trace).re = _
  have he (i j : I) : R.matrix (E.op y) j i = conj (R.matrix (E.op y) i j) := by
    simpa only [Matrix.conjTranspose_apply, starRingEnd_apply] using
      (congrArg (fun B : Matrix I I ℂ => B j i) (R.matrix_pos (E.pos y)).isHermitian.eq).symm
  have hr (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp
  rw [hr, ← Complex.real_smul, ← Matrix.trace_smul,
      ← Matrix.mul_smul, R.posterior_smul, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, block_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he i j]
  ring

theorem joint_first : (R.jointLaw E).observe Prod.fst = R.marginal E := by
  classical
  suffices h : ((R.jointLaw E).observe Prod.fst).w = (R.marginal E).w by
    generalize (R.jointLaw E).observe Prod.fst = a at *
    generalize R.marginal E = b at *
    cases a; cases b; congr
  funext x
  simp only [Law.observe, Law.cell, jointLaw, conditionalJoint, Finset.sum_filter,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, Law.total]

theorem joint_symm (x y : X) : (R.jointLaw E).w (x,y) = (R.jointLaw E).w (y,x) := by
  rw [R.joint_entry, R.joint_entry]
  conv_rhs => rw [← Complex.conj_re]
  simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem joint_second : (R.jointLaw E).observe Prod.snd = R.marginal E := by
  classical
  rw [← R.joint_first E]
  suffices h : ((R.jointLaw E).observe Prod.snd).w = ((R.jointLaw E).observe Prod.fst).w by
    generalize (R.jointLaw E).observe Prod.snd = a at *
    generalize (R.jointLaw E).observe Prod.fst = b at *
    cases a; cases b; congr
  funext y
  simp only [Law.observe, Law.cell, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [R.joint_symm E]

theorem log_le_entropy (M : X → X → ℝ) (hp : ∀ x y, 0 < M x y)
    (h : ∑ x, ∑ y, (R.marginal E).w x * (R.marginal E).w y * M x y ≤ 1) :
    (R.jointLaw E).mean (fun xy => Real.log (M xy.1 xy.2)) ≤ R.law.entropy := by
  classical
  apply (log_test (R.joint_first E) (R.joint_second E) M hp h).trans
  apply (holevo_bound (R.marginal E) (R.posterior E) (R.povm E)).trans
  rw [holevoChi, R.posterior_mean, lawDensity_entropy]
  exact sub_le_self _ ((R.marginal E).mean_nonneg fun x =>
    (R.posterior E x).vonNeumannEntropy_nonneg)

end Ensemble

end TruthMines.ThermalPressure
