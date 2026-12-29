module

public import TruthMines.Results.ThermalPressure.Measurement

/-!
# Information available in the second copy of a thermal state
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## An information bound on joint readouts of a thermal purification
-/

section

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

end

/-!
## Spectral calculation of joint readout moments
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

omit [Fintype I] in
private lemma exchange (f : X → X → Y → Y → ℂ) :
    ∑ x, ∑ y, ∑ i, ∑ j, f x y i j = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (X × X)))
    (t := (Finset.univ : Finset (Y × Y)))
    (f := fun x i => f x.1 x.2 i.1 i.2)
  simpa only [Fintype.sum_prod_type] using h

theorem matrix_flip (x : X) (i j : I) :
    conj (R.matrix (E.op x) i j) = R.matrix (E.op x) j i := by
  rw [matrix_apply, matrix_apply, inner_conj_symm, (E.positive x).inner_left_eq_inner_right]

theorem joint_cast (x y : X) :
    ((R.jointLaw E).w (x,y) : ℂ) =
    ∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
      conj (R.matrix (E.op y) i j)) := by
  rw [R.joint_entry]
  suffices h :
      conj (∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
        conj (R.matrix (E.op y) i j))) =
      ∑ i, ∑ j, (R.u i : ℂ) * R.u j * (R.matrix (E.op x) i j *
        conj (R.matrix (E.op y) i j)) by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      have hi := congrArg Complex.im h
      rw [Complex.conj_im] at hi
      linarith
  simp only [map_sum, map_mul, Complex.conj_ofReal, R.matrix_flip]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrix_readout (h : X → ℂ) (i j : I) :
    R.matrix (E.readout h) i j = ∑ x, h x * R.matrix (E.op x) i j := by
  simp only [matrix_apply, E.readout_apply, inner_sum, inner_smul_right]

/-- The moment across the two halves of a purification. -/
def affinity (A : H →L[ℂ] H) : ℝ :=
  ∑ i, ∑ j, R.u i * R.u j * ‖R.matrix A i j‖ ^ 2

theorem readout_moment (h : X → ℂ) :
    (R.jointLaw E).mean (fun xy => (h xy.1 * conj (h xy.2)).re) =
      R.affinity (E.readout h) := by
  have hm : ∑ x, ∑ y, ((R.jointLaw E).w (x,y) : ℂ) * (h x * conj (h y)) =
      (R.affinity (E.readout h) : ℂ) := by
    simp only [R.joint_cast, Finset.sum_mul]
    rw [exchange]
    simp only [affinity, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj', R.matrix_readout, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  simpa [Law.mean, Fintype.sum_prod_type, Complex.re_sum] using congrArg Complex.re hm

theorem joint_reduce (F : Measurement H Y) [CompleteSpace H]
    (hc : ∀ x y, Commute (E.op x) (F.op y)) (x z : X) :
    ∑ y, ∑ w, (R.jointLaw (E.joint F hc)).w ((x,y),(z,w)) =
      (R.jointLaw E).w (x,z) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, joint_cast]
  rw [exchange]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← Matrix.sum_apply,
    ← R.matrix_sum, E.joint_sum F hc]

end Ensemble

end

/-!
## Positive-frequency weights and the two-copy moment
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable (R : Ensemble H I) (P : I → I → Prop) [DecidableRel P]

/-- Column mass selected by a relation on ordered pairs (source, target). -/
def selected (A : H →L[ℂ] H) : ℝ :=
  ∑ i, ∑ j, if P i j then R.u i ^ 2 * ‖R.matrix A j i‖ ^ 2 else 0

theorem selected_le (B : H →L[ℂ] H) : R.selected P B ≤ R.mass B := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (R.ortho.sum_inner_products_le (s := Finset.univ) (B (R.e i))) (sq_nonneg (R.u i)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem selected_sub (A B : H →L[ℂ] H) :
    R.selected P A ≤ 2 * R.selected P (A - B) + 2 * R.mass B := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (R.selected_le P B) (by norm_num : (0:ℝ) ≤ 2)) _)
  simp only [selected, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rw [← mul_left_comm (R.u i ^ 2) 2, ← mul_left_comm (R.u i ^ 2) 2, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h : R.matrix A j i = R.matrix (A-B) j i + R.matrix B j i := by
      simp [matrix_apply]
    conv_lhs => rw [h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖R.matrix (A-B) j i‖ - ‖R.matrix B j i‖)]
  simp

theorem selected_affinity {α : ℝ} (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (B : H →L[ℂ] H) :
    α * R.selected P B ≤ R.affinity B := by
  rw [affinity, Finset.sum_comm]
  simp only [selected, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  next h =>
    rw [← mul_assoc, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hp i j h) (R.nonneg i)) (sq_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg (R.nonneg _) (R.nonneg _)) (sq_nonneg _)

theorem affinity_charge [CompleteSpace H] {α η : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j) (A B : H →L[ℂ] H)
    (hb : R.mass B ≤ R.mass (star A)) :
    α^2 * η * (R.selected P A - 2 * R.mass (star A) - η) ≤ R.affinity (A - B)^2 := by
  have h : R.selected P A - 2 * R.mass (star A) ≤ 2 * R.selected P (A-B) := by
    linarith [R.selected_sub P A B]
  have h' : α * (R.selected P A - 2 * R.mass (star A)) ≤ 2 * R.affinity (A-B) := by
    linarith [mul_le_mul_of_nonneg_left h ha, R.selected_affinity P hp (A-B)]
  linarith [mul_le_mul_of_nonneg_left h' (mul_nonneg ha he),
    sq_nonneg (R.affinity (A-B) - α*η)]

end Ensemble

end

end TruthMines.ThermalPressure
