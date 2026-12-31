module

public import TruthMines.Core.InformationTheory.Quantum.RelativeEntropyDataProcessing

/-!
# Holevo's information bound for finite measurements

Sample a finite ensemble of density matrices according to a native finite probability law
and measure by an arbitrary finite-outcome POVM. The classical mutual information between
the ensemble label and the outcome is bounded by the von Neumann entropy of the mean state
minus the average entropy of the ensemble members.

For every positive-weight member, the mean state is a supported reference. Apply native
Umegaki data processing to these pairs to show that the Holevo quantity cannot increase
under a channel. The actual POVM channel produces diagonal states with the Born
probabilities; the finite Shannon chain rule identifies their Holevo quantity with the
mutual information of the induced classical joint law.

This is the non-strict information bound, not an equality characterization, the
Holevo–Helstrom discrimination theorem, or the HSW asymptotic coding theorem.
Reference: A. S. Holevo, *Bounds for the Quantity of Information Transmitted by a Quantum
Communication Channel*, Probl. Inf. Transm. **9** (1973), 177–183, §3, inequality (10),
<https://www.mathnet.ru/eng/ppi/v9/i3/p3>.
-/

public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open TruthMines.Core TruthMines.Core.InformationTheory

namespace TruthMines.Core.InformationTheory.Quantum

section Ensemble

variable {X : Type} [Fintype X]
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The density matrix obtained by averaging an ensemble with the given finite law. -/
@[expose] noncomputable def meanState (p : Law X) (ρ : X → DensityMatrix I) : DensityMatrix I where
  mat := ∑ x, p.w x • (ρ x).mat
  posSemidef := Matrix.posSemidef_sum Finset.univ fun x _ => (ρ x).posSemidef.smul (p.nonneg x)
  trace_one := by
    calc (∑ x, p.w x • (ρ x).mat).trace = ∑ x, (p.w x : ℂ) := by
          simp [Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul, DensityMatrix.trace_one]
      _ = 1 := by rw [← Complex.ofReal_sum, p.total, Complex.ofReal_one]

omit [DecidableEq I] [DecidableEq J] in
private theorem meanState_map (p : Law X) (ρ : X → DensityMatrix I) (Φ : QuantumChannel I J) :
    meanState p (fun x => Φ.applyDensity (ρ x)) = Φ.applyDensity (meanState p ρ) := by
  apply DensityMatrix.ext
  change (∑ x, p.w x • Φ.map (ρ x).mat) = Φ.map (∑ x, p.w x • (ρ x).mat)
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_smul Φ.map (p.w x : ℂ) (ρ x).mat).symm

omit [DecidableEq I] in
private theorem supported_of_weighted_diff_psd {A B : Matrix I I ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hR : (B - c • A).PosSemidef) :
    relativeEntropySupported A B := by
  intro v hv
  have ha := RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)
  have hr := (RCLike.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg v)).1
  have hreal : (star v ⬝ᵥ ((B - c • A) *ᵥ v)).re =
      -(c * (star v ⬝ᵥ (A *ᵥ v)).re) := by
    change (star v ⬝ᵥ ((B - (c : ℂ) • A) *ᵥ v)).re = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hv, dotProduct_zero]
    simp [Complex.mul_re]
  change 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧ (star v ⬝ᵥ (A *ᵥ v)).im = 0 at ha
  change 0 ≤ (star v ⬝ᵥ ((B - c • A) *ᵥ v)).re at hr
  rw [hreal] at hr
  apply hA.dotProduct_mulVec_zero_iff.mp
  have hz : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := by
    by_contra hn
    have hh := mul_pos hc (lt_of_le_of_ne ha.1 (Ne.symm hn))
    linarith
  exact Complex.ext hz ha.2

omit [DecidableEq I] in
theorem component_supportedOn_mean (p : Law X) (ρ : X → DensityMatrix I)
    (x : X) (hx : 0 < p.w x) : relativeEntropySupported (ρ x).mat (meanState p ρ).mat := by
  classical
  apply supported_of_weighted_diff_psd (ρ x).posSemidef hx
  change ((∑ y, p.w y • (ρ y).mat) - p.w x • (ρ x).mat).PosSemidef
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun y _ => (ρ y).posSemidef.smul (p.nonneg y)

/-- The Holevo quantity of a finite ensemble, measured in nats. -/
@[expose] noncomputable def holevoChi (p : Law X) (ρ : X → DensityMatrix I) : ℝ :=
  (meanState p ρ).vonNeumannEntropy - p.mean (fun x => (ρ x).vonNeumannEntropy)

omit [DecidableEq I] in
private theorem trace_re_mean_mul (p : Law X) (ρ : X → DensityMatrix I) (L : Matrix I I ℂ) :
    ((meanState p ρ).mat * L).trace.re = ∑ x, p.w x * ((ρ x).mat * L).trace.re := by
  change ((∑ x, p.w x • (ρ x).mat) * L).trace.re = _
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re]

private theorem trace_log_state (ρ : DensityMatrix I) :
    (ρ.mat * CFC.log ρ.mat).trace.re = -ρ.vonNeumannEntropy := by
  rw [mul_cfc_log_eq_neg_cfc_negMulLog ρ.isHermitian, Matrix.trace_neg, Complex.neg_re]
  exact congrArg Neg.neg ρ.matrixVonNeumannTraceEntropy_mat

private theorem raw_for_state (ρ : DensityMatrix I) (Q : Matrix I I ℂ) :
    posDefRelativeEntropy ρ.mat Q =
      -ρ.vonNeumannEntropy - (ρ.mat * CFC.log Q).trace.re := by
  rw [posDefRelativeEntropy, mul_sub, Matrix.trace_sub, Complex.sub_re, trace_log_state]

-- This algebraic identity uses the total trace-log expression. Zero prior weights
-- multiply it by zero, even when the corresponding component is not supported.
private theorem holevoChi_eq_mean_raw (p : Law X) (ρ : X → DensityMatrix I) :
    holevoChi p ρ = p.mean (fun x => posDefRelativeEntropy (ρ x).mat (meanState p ρ).mat) := by
  simp only [holevoChi, Law.mean, raw_for_state, mul_sub, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← trace_re_mean_mul, trace_log_state]
  ring

theorem holevoChi_channel_le (p : Law X) (ρ : X → DensityMatrix I) (Φ : QuantumChannel I J) :
    holevoChi p (fun x => Φ.applyDensity (ρ x)) ≤ holevoChi p ρ := by
  rw [holevoChi_eq_mean_raw, holevoChi_eq_mean_raw]
  apply p.mono
  intro x hx
  have hs := component_supportedOn_mean p ρ x hx
  have ht := component_supportedOn_mean p (fun x => Φ.applyDensity (ρ x)) x hx
  have h := Φ.matrixUmegakiRelativeEntropy_le (ρ x).posSemidef (meanState p ρ).posSemidef
  change matrixUmegakiRelativeEntropy (Φ.applyDensity (ρ x)).mat
      (Φ.applyDensity (meanState p ρ)).mat ≤ _ at h
  rw [← meanState_map p ρ Φ, matrixUmegakiRelativeEntropy_of_supported ht,
    matrixUmegakiRelativeEntropy_of_supported hs] at h
  exact EReal.coe_le_coe_iff.mp h

end Ensemble

section Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The diagonal density operator of a finite probability law. -/
@[expose] def lawDensity (p : Law X) : DensityMatrix X where
  mat := Matrix.diagonal fun x => (p.w x : ℂ)
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun x => by
    simpa using p.nonneg x)
  trace_one := by
    rw [Matrix.trace_diagonal]
    exact_mod_cast p.total

/-- On a diagonal state von Neumann entropy agrees with the native Shannon entropy. -/
theorem lawDensity_entropy (p : Law X) : (lawDensity p).vonNeumannEntropy = p.entropy := by
  rw [DensityMatrix.vonNeumannEntropy_of_diagonal (lawDensity p) p.w rfl]
  simp only [Law.entropy, Law.mean, Real.negMulLog_def, mul_neg, neg_mul]

/-- A joint law that draws the second component from the conditional law of the first. -/
@[expose] def conditionalJoint (p : Law X) (q : X → Law Y) : Law (X × Y) where
  w xy := p.w xy.1 * (q xy.1).w xy.2
  nonneg xy := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun x => (q x).total, mul_one, p.total]

/-- The classical mutual information of a native finite joint law, in nats. -/
@[expose] noncomputable def classicalMutualInformation (r : Law (X × Y)) : ℝ :=
  (r.observe Prod.fst).entropy + (r.observe Prod.snd).entropy - r.entropy

omit [DecidableEq X] in
private theorem law_eq_of_w {p q : Law X} (h : p.w = q.w) : p = q := by
  cases p
  cases q
  cases h
  rfl

omit [DecidableEq Y] in
private theorem conditionalJoint_observe_fst (p : Law X) (q : X → Law Y) :
    (conditionalJoint p q).observe Prod.fst = p := by
  apply law_eq_of_w
  funext x
  simp only [Law.observe, Law.cell, Finset.sum_filter, conditionalJoint]
  rw [Fintype.sum_prod_type]
  have hh (a : X) :
      (∑ y : Y, if a = x then p.w a * (q a).w y else 0) =
        if a = x then p.w a else 0 := by
    by_cases ha : a = x
    · subst a
      simp [← Finset.mul_sum, (q x).total]
    · simp [ha]
  simp [hh]

omit [DecidableEq X] in
private theorem conditionalJoint_observe_snd_w (p : Law X) (q : X → Law Y) (y : Y) :
    ((conditionalJoint p q).observe Prod.snd).w y = ∑ x, p.w x * (q x).w y := by
  simp only [Law.observe, Law.cell, Finset.sum_filter, conditionalJoint]
  rw [Fintype.sum_prod_type]
  simp

omit [DecidableEq X] in
private theorem meanState_lawDensity (p : Law X) (q : X → Law Y) :
    meanState p (fun x => lawDensity (q x)) =
      lawDensity ((conditionalJoint p q).observe Prod.snd) := by
  apply DensityMatrix.ext
  ext y z
  change (∑ x, p.w x • Matrix.diagonal (fun y => ((q x).w y : ℂ))) y z =
    Matrix.diagonal (fun y => (((conditionalJoint p q).observe Prod.snd).w y : ℂ)) y z
  by_cases h : y = z
  · subst z
    rw [Matrix.diagonal_apply_eq, conditionalJoint_observe_snd_w]
    simp [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]

private theorem negLog_mass_mul (u v : ℝ) :
    (u * v) * (- Real.log (u * v)) =
      (u * (- Real.log u)) * v + u * (v * (- Real.log v)) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  rw [Real.log_mul hu hv]
  ring

omit [DecidableEq X] [DecidableEq Y] in
private theorem conditionalJoint_entropy (p : Law X) (q : X → Law Y) :
    (conditionalJoint p q).entropy = p.entropy + p.mean (fun x => (q x).entropy) := by
  simp only [Law.entropy, Law.mean, conditionalJoint]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, ((p.w x * (- Real.log (p.w x))) +
        p.w x * (∑ y, (q x).w y * (- Real.log ((q x).w y)))) := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [negLog_mass_mul, Finset.sum_add_distrib, ← Finset.mul_sum, (q x).total, mul_one]
    _ = _ := Finset.sum_add_distrib

omit [DecidableEq Y] in
/-- For a joint law specified by a prior and conditional laws, the mutual information
is the entropy of the outcome marginal minus the mean conditional entropy. -/
theorem classicalMutualInformation_conditionalJoint (p : Law X) (q : X → Law Y) :
    classicalMutualInformation (conditionalJoint p q) =
      ((conditionalJoint p q).observe Prod.snd).entropy - p.mean (fun x => (q x).entropy) := by
  rw [classicalMutualInformation, conditionalJoint_observe_fst, conditionalJoint_entropy]
  ring

private theorem holevoChi_lawDensity (p : Law X) (q : X → Law Y) :
    holevoChi p (fun x => lawDensity (q x)) =
      classicalMutualInformation (conditionalJoint p q) := by
  rw [holevoChi, meanState_lawDensity, lawDensity_entropy, classicalMutualInformation_conditionalJoint]
  simp_rw [lawDensity_entropy]

end Classical

section Measurement

variable {Y : Type} {I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

/-- Finite-outcome measurement by positive operators summing to the identity. -/
structure FinitePOVM (Y : Type) (I : Type*) [Fintype Y] [DecidableEq I] where
  effect : Y → Matrix I I ℂ
  positive : ∀ y, (effect y).PosSemidef
  complete : ∑ y, effect y = 1

namespace FinitePOVM

private noncomputable def factor (E : FinitePOVM Y I) (y : Y) : Matrix I I ℂ :=
  CFC.sqrt (E.effect y)

omit [DecidableEq Y] in
private theorem factor_spec (E : FinitePOVM Y I) (y : Y) :
    (E.factor y)ᴴ * E.factor y = E.effect y := by
  have h : (E.factor y).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E.effect y))).isHermitian
  rw [h.eq]
  exact CFC.sqrt_mul_sqrt_self _ (E.positive y).nonneg

private noncomputable def outcomeKraus (E : FinitePOVM Y I) (yi : Y × I) : Matrix Y I ℂ :=
  Matrix.of fun y j => if y = yi.1 then E.factor yi.1 yi.2 j else 0

private theorem kraus_adjoint_mul_outcome (E : FinitePOVM Y I) (y : Y) :
    (∑ i : I, (E.outcomeKraus (y,i))ᴴ * E.outcomeKraus (y,i)) = E.effect y := by
  rw [← E.factor_spec y]
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, outcomeKraus,
    Matrix.of_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and,
    and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def channel (E : FinitePOVM Y I) : QuantumChannel I Y where
  map := krausSuperop E.outcomeKraus
  cp := isCompletelyPositive_krausSuperop _
  tp := (isTracePreserving_krausSuperop_iff _).mpr (by
    rw [Fintype.sum_prod_type]
    simp_rw [kraus_adjoint_mul_outcome]
    exact E.complete)

private theorem kraus_output_entry (E : FinitePOVM Y I) (M : Matrix I I ℂ)
    (y k l : Y) (i : I) :
    (E.outcomeKraus (y,i) * M * (E.outcomeKraus (y,i))ᴴ) k l =
      if k = y ∧ l = y then (E.factor y * M * (E.factor y)ᴴ) i i else 0 := by
  by_cases hk : k = y <;> by_cases hl : l = y <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, outcomeKraus, hk, hl]

theorem channel_apply (E : FinitePOVM Y I) (M : Matrix I I ℂ) :
    E.channel M = Matrix.diagonal (fun y => (E.effect y * M).trace) := by
  change krausSuperop E.outcomeKraus M = _
  ext k l
  rw [krausSuperop_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [kraus_output_entry]
  by_cases h : k = l
  · subst l
    simp only [and_self, Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      change ((E.factor k * M) * (E.factor k)ᴴ).trace = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, E.factor_spec]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · simp only [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun y _ => ?_
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬(k = y ∧ l = y) := fun h' => h (h'.1.trans h'.2.symm)
    simp [hn]

@[expose] def outcomeLaw (E : FinitePOVM Y I) (ρ : DensityMatrix I) : Law Y where
  w y := ((E.effect y * ρ.mat).trace).re
  nonneg y := by
    have h := (hsInner_posSemidef_nonneg (E.positive y) ρ.posSemidef).1
    rwa [TruthMines.Core.LinearAlgebra.hsInner, (E.positive y).isHermitian.eq] at h
  total := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, E.complete, one_mul,
      ρ.trace_one, Complex.one_re]

theorem applyDensity_channel (E : FinitePOVM Y I) (ρ : DensityMatrix I) :
    E.channel.applyDensity ρ = lawDensity (E.outcomeLaw ρ) := by
  apply DensityMatrix.ext
  rw [QuantumChannel.applyDensity_mat, channel_apply]
  change Matrix.diagonal (fun y => (E.effect y * ρ.mat).trace) =
    Matrix.diagonal (fun y => (((E.effect y * ρ.mat).trace).re : ℂ))
  congr 1
  funext y
  have h := (hsInner_posSemidef_nonneg (E.positive y) ρ.posSemidef).2
  rw [TruthMines.Core.LinearAlgebra.hsInner, (E.positive y).isHermitian.eq] at h
  exact Complex.ext rfl (by simpa using h)

end FinitePOVM

end Measurement

section Holevo

variable {X Y : Type} {I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq I]

/-- Holevo's finite-measurement information bound. -/
theorem holevo_bound (p : Law X) (ρ : X → DensityMatrix I) (E : FinitePOVM Y I) :
    classicalMutualInformation (conditionalJoint p (fun x => E.outcomeLaw (ρ x))) ≤ holevoChi p ρ := by
  have h := holevoChi_channel_le p ρ E.channel
  simp_rw [E.applyDensity_channel] at h
  rw [holevoChi_lawDensity] at h
  exact h

end Holevo

end TruthMines.Core.InformationTheory.Quantum
