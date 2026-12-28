module

public import TruthMines.Results.ThermalPressure.Prediction
public import TruthMines.Results.ThermalPressure.Purification
public import TruthMines.Results.ThermalPressure.Data
public import TruthMines.Results.ThermalPressure.Measurement
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode

/-!
# Thermal entropy cost of spatially separated local operators

The bound `band_cost` will be applied to nonnormal operators on the full
physical Hilbert space. Only the spectral ensemble is truncated in the
proof. All measurements are made on the original space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Reading a family of localized contractions in sequence
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable [CompleteSpace H] (R : Ensemble H I) (P : I → I → Prop) [DecidableRel P]
  {α η : ℝ}

open Measurement in
private theorem add_cell (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (E : Measurement H X) (M : Test (R.marginal E))
    (A : H →L[ℂ] H) (hn : ‖A‖ ≤ 1)
    (hc : ∀ x y, Commute (E.op x) ((single A hn).op y)) :
    ∃ N : Test (R.marginal (E.joint (single A hn) hc)),
      2048 * M.score (R.jointLaw E) + α^2 * η * (R.selected P A - 2 * R.mass (star A) - η) ≤
        2048 * N.score (R.jointLaw (E.joint (single A hn) hc)) := by
  let F := single A hn
  let J := R.jointLaw (E.joint F hc)
  have hg (i) : ‖code i‖ ≤ 2 := (norm_code i).le
  let d : Test.Innovation (R.marginal E) (R.marginal (E.joint F hc)) :=
    { h := fun a => code a.2 - R.predict E F hc code a.1
      bound := fun a => (norm_sub_le _ _).trans (by
        linarith [hg a.2, R.predict_norm E F hc code hg a.1])
      marginal := R.marginal_joint E F hc
      center := R.predict_center E F hc code hg }
  have hm : d.coeff J = R.affinity (A - E.readout (R.predict E F hc code)) := by
    refine (R.readout_moment (E.joint F hc) d.h).trans ?_
    unfold d
    rw [E.joint_readout F hc, show F.readout code = A from single_readout A hn]
  have hb := R.predict_mass E F hc code hg
  rw [show F.readout code = A from single_readout A hn] at hb
  refine ⟨d.extend M J, ?_⟩
  have ht := d.extend_score M J (R.jointLaw E) (R.joint_reduce E F hc)
  rw [hm] at ht
  change _ ≤ 2048 * (d.extend M J).score J
  linarith [R.affinity_charge P ha he hp _ _ hb]

open Measurement

variable {Z : Type*} (A : Z → H →L[ℂ] H)

private theorem commute_effects {B D : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (h : Commute B D) (k : Commute B (star D)) (i j : Fin 4) :
    Commute ((single B hb).op i) ((single D hd).op j) := by
  apply Commute.symm
  apply commute_single hb
  · exact (commute_single hd h k j).symm
  · have e : Commute (star B) D := by
      simpa only [star_star] using k.star_star
    exact (commute_single hd e h.star_star j).symm

private theorem sequence_test (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (hn : ∀ z, ‖A z‖ ≤ 1) (s : Finset Z)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    ∃ (X : Type) (_inst : Fintype X) (E : Measurement H X) (M : Test (R.marginal E)),
      (∀ B : H →L[ℂ] H, (∀ z ∈ s, ∀ i, Commute ((single (A z) (hn z)).op i) B) →
        ∀ x, Commute (E.op x) B) ∧
      α^2 * η * (∑ z ∈ s, (R.selected P (A z) - 2 * R.mass (star (A z)) - η)) ≤
        2048 * M.score (R.jointLaw E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let E : Measurement H Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    let q := R.marginal E
    let M : Test q := ⟨fun _ _ => 1, fun _ _ => one_pos, by
      simp only [mul_one, ← Finset.mul_sum, q.total, le_refl]⟩
    refine ⟨Unit, inferInstance, E, M, fun B _ _ => Commute.one_left B, ?_⟩
    simp [M, Test.score]
  | @insert z s hz ih =>
    have hs := Finset.subset_insert z s
    obtain ⟨X, iX, E, M, hE, hM⟩ :=
      ih (fun x hx y hy => hc x (hs hx) y (hs hy))
    have hEF (x : X) (i : Fin 4) : Commute (E.op x) ((single (A z) (hn z)).op i) := by
      apply hE _ _ x
      intro y hy j
      have h := hc y (hs hy) z (Finset.mem_insert_self ..) (by rintro rfl; contradiction)
      exact commute_effects (hn y) (hn z) h.1 h.2 j i
    obtain ⟨N, hN⟩ := R.add_cell P ha he hp E M _ (hn z) hEF
    refine ⟨X × Fin 4, inferInstance, E.joint _ hEF, N, ?_, ?_⟩
    · intro B hB x
      exact (hE B (fun y hy => hB y (hs hy)) x.1).mul_left
        (hB z (Finset.mem_insert_self ..) x.2)
    rw [Finset.sum_insert hz]
    linarith

/-- For disjoint cells the *sum* of the one-way transition weights costs
entropy. No independence of the measured outcomes is required. -/
theorem selected_entropy (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (hn : ∀ z, ‖A z‖ ≤ 1) (s : Finset Z)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    α^2 * η * (∑ z ∈ s, (R.selected P (A z) - 2 * R.mass (star (A z)) - η)) ≤
      2048 * R.law.entropy := by
  obtain ⟨X, iX, E, M, _, hM⟩ := R.sequence_test P A ha he hp hn s hc
  exact hM.trans (mul_le_mul_of_nonneg_left (R.log_le_entropy E M.M M.pos M.total)
    (by norm_num))

end Ensemble

end

/-!
## Finite thermal columns and a Rényi bound with the full numerator
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open TruthMines.Core.InformationTheory

variable (T : ThermalTransfer H)

/-- Unnormalized partition function on a finite set of spectral columns. -/
def partialZ (p : ℕ) (s : Finset T.Index) : ℝ := ∑ i ∈ s, T.value i ^ p

variable {m t : ℕ} {s : Finset T.Index}

/-- Use the actual eigenvectors and renormalize their weights. -/
def columns (h : 0 < partialZ T (2*m) s) : Ensemble H s where
  e i := T.basis i
  ortho := T.basis.orthonormal.comp (fun i : s => i.val) Subtype.val_injective
  u i := T.value i ^ m / Real.sqrt (partialZ T (2*m) s)
  nonneg i := div_nonneg (pow_nonneg (T.nonneg _) _) (Real.sqrt_nonneg _)
  total := by
    simp only [div_pow, Real.sq_sqrt h.le, ← pow_mul, mul_comm m 2, ← Finset.sum_div]
    rw [Finset.sum_coe_sort (f := fun i => T.value i ^ (2*m))]
    exact div_self h.ne'

theorem columns_weight (h : 0 < partialZ T (2*m) s) (i : s) :
    (columns T h).u i ^ 2 = T.value i ^ (2*m) / partialZ T (2*m) s := by
  simp only [columns, div_pow, Real.sq_sqrt h.le, ← pow_mul, mul_comm m 2]

private theorem columns_value_pos (h : 0 < partialZ T (2*m) s) (hm : 0 < m)
    (i : s) (hi : 0 < (columns T h).law.w i) : 0 < T.value i := by
  change 0 < (columns T h).u i ^ 2 at hi
  rw [columns_weight] at hi
  refine (T.nonneg _).lt_of_ne ?_
  intro hz
  rw [← hz, zero_pow (by omega : 2*m ≠ 0), zero_div] at hi
  exact lt_irrefl _ hi

/-- The comparison law uses the *full* partition function at time t,
and hence is only a subprobability on the retained columns. -/
theorem entropy_columns (h : 0 < partialZ T (2*m) s) (ht : 0 < t) (hm : t < 2*m) :
    (columns T h).law.entropy ≤
      (↑(2*m : ℕ) * Real.log (T.Z t) - t * Real.log (partialZ T (2*m) s)) /
        ((↑(2*m : ℕ) : ℝ) - t) := by
  let p := (columns T h).law
  have hq : ∑ i : s, T.mass t i ≤ 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_le_hasSum _ (fun i _ => T.mass_nonneg ht i) (T.hasSum_mass ht)
  have hg := p.gibbs (fun i => T.mass t i) (fun i => T.mass_nonneg ht _) hq
    (fun i hi => div_pos (pow_pos (columns_value_pos T h (by omega) i hi) _) (T.pos t ht))
  have he : p.mean (fun i => (↑(2*m : ℕ) : ℝ) * -Real.log (T.mass t i)) =
      p.mean (fun i => t * -Real.log (p.w i) +
        (↑(2*m : ℕ) * Real.log (T.Z t) - t * Real.log (partialZ T (2*m) s))) := by
    refine p.congr fun i hi => ?_
    have hv := columns_value_pos T h (by omega) i hi
    rw [show p.w i = _ from columns_weight T h i, ThermalTransfer.mass,
      Real.log_div (pow_pos hv _).ne' (T.pos t ht).ne',
      Real.log_div (pow_pos hv _).ne' h.ne', Real.log_pow, Real.log_pow]
    ring
  rw [p.mul, p.add, p.mul, p.const] at he
  change p.entropy ≤ _
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hm))]
  unfold Law.entropy at *
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (2*m))]

theorem columns_ratio {r : ℝ} (hr : 0 ≤ r) (h : 0 < partialZ T (2*m) s) (i j : s)
    (hij : r * T.value i ≤ T.value j) :
    r^m * (columns T h).u i ≤ (columns T h).u j := by
  simp only [columns, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg hr (T.nonneg _)) hij _) (Real.sqrt_nonneg _)

end

/-!
## Removing the spectral cutoff
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {m p t : ℕ} {s : Finset T.Index}

theorem columns_sum {p : ℕ} (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun i => T.mass p i * ‖A (T.basis i)‖ ^ 2) (T.pair p 0 0 A).re := by
  refine (Complex.reCLM.hasSum (T.hasSum_pair p 0 0 (by simpa using hp) A)).congr_fun
    fun i => ?_
  simp only [Complex.reCLM_apply, ThermalTransfer.row, mul_zero, add_zero,
    Nat.sub_zero, pow_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    ThermalTransfer.mass]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change _ = _ * ((↑‖A (T.basis i)‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private def finiteMass (p : ℕ) (A : H →L[ℂ] H) (s : Finset T.Index) : ℝ :=
  T.Z p / partialZ T p s * ∑ i ∈ s, T.mass p i * ‖A (T.basis i)‖ ^ 2

private def finiteBand (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) (s : Finset T.Index) : ℝ :=
  T.Z p / partialZ T p s * ∑ ij ∈ s ×ˢ s,
    if r * T.value ij.1 ≤ T.value ij.2 then T.weight p 0 0 A ij else 0

private theorem finite_mass (h : 0 < partialZ T (2*m) s) (hm : 0 < 2*m)
    (A : H →L[ℂ] H) :
    (columns T h).mass A = finiteMass T (2*m) A s := by
  have hz := T.pos _ hm
  rw [finiteMass, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [columns_weight T h, ThermalTransfer.mass]
  change _ * ‖A (T.basis i)‖ ^ 2 = _
  field_simp

private theorem finite_band (h : 0 < partialZ T (2*m) s) (hm : 0 < 2*m)
    (r : ℝ) (A : H →L[ℂ] H) :
    (columns T h).selected (fun i j : s => r * T.value i ≤ T.value j) A =
      finiteBand T (2*m) r A s := by
  have hz := T.pos _ hm
  rw [finiteBand, Finset.sum_product, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [columns_weight T h, Ensemble.matrix_apply, ThermalTransfer.weight, mul_zero,
    add_zero, Nat.sub_zero, pow_zero, mul_one]
  split
  · change _ * ‖⟪T.basis j, A (T.basis i)⟫_ℂ‖ ^ 2 = _
    field_simp
  rw [mul_zero]

private theorem factor_limit (hp : 0 < p) :
    Tendsto (fun s => T.Z p / partialZ T p s) atTop (𝓝 1) := by
  have h : Tendsto (partialZ T p) atTop (𝓝 (T.Z p)) := T.powers p hp
  simpa only [div_self (T.pos p hp).ne'] using! (tendsto_const_nhds (x := T.Z p)).div h (T.pos p hp).ne'

private theorem mass_limit (hp : 0 < p) (A : H →L[ℂ] H) :
    Tendsto (finiteMass T p A) atTop (𝓝 (T.pair p 0 0 A).re) := by
  have h : Tendsto (fun s : Finset T.Index => ∑ i ∈ s, T.mass p i * ‖A (T.basis i)‖ ^ 2)
      atTop (𝓝 (T.pair p 0 0 A).re) := columns_sum T hp A
  unfold finiteMass
  simpa only [one_mul] using (factor_limit T hp).mul h

private theorem band_limit (hp : 0 < p) (r : ℝ) (A : H →L[ℂ] H) :
    Tendsto (finiteBand T p r A) atTop (𝓝 (band T p r A)) := by
  have h : Tendsto (fun s : Finset (T.Index × T.Index) => ∑ ij ∈ s,
      if r * T.value ij.1 ≤ T.value ij.2 then T.weight p 0 0 A ij else 0)
      atTop (𝓝 (band T p r A)) := (band_summable T hp r A).hasSum
  have hd : Tendsto (fun s : Finset T.Index => (s,s)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  unfold finiteBand
  simpa only [one_mul, Function.comp_apply] using (factor_limit T hp).mul
    (h.comp (tendsto_finsetProd_atTop.comp hd))

/-- Extensive cost of one-way spectral transitions. The entropy of the
purification is charged only once for the whole family. -/
theorem band_cost {r η : ℝ} (ht : 0 < t) (hm : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η)
    {Z : Type*} (A : Z → H →L[ℂ] H) (hn : ∀ z, ‖A z‖ ≤ 1) (u : Finset Z)
    (hc : ∀ x ∈ u, ∀ z ∈ u, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    r^(2*m) * η * (∑ z ∈ u, (band T (2*m) r (A z) - 2 * reverseMass T (2*m) (A z) - η)) ≤
      2048 * thermalCost T t (2*m) := by
  have hp := ht.trans hm
  have hz := T.pos _ hp
  have hl : Tendsto (partialZ T (2*m)) atTop (𝓝 (T.Z (2*m))) := T.powers _ hp
  have h1 := tendsto_finsetSum u (fun z _ =>
    ((band_limit T hp r (A z)).sub ((mass_limit T hp (star (A z))).const_mul 2)).sub_const η)
  have h2 := ((tendsto_const_nhds (x := (↑(2*m : ℕ) : ℝ) * Real.log (T.Z t))).sub
    ((hl.log hz.ne').const_mul (↑t : ℝ))).div_const ((↑(2*m : ℕ) : ℝ) - t)
  apply le_of_tendsto_of_tendsto (h1.const_mul (r^(2*m) * η)) (h2.const_mul 2048)
  filter_upwards [hl.eventually (lt_mem_nhds hz)] with s hs
  have h := (columns T hs).selected_entropy
    (fun i j : s => r * T.value i ≤ T.value j) A (pow_nonneg hr m) he
    (columns_ratio T hr hs) hn u hc
  simp only [finite_band T hs hp, finite_mass T hs hp, ← pow_mul, mul_comm m 2] at h
  exact h.trans (mul_le_mul_of_nonneg_left (entropy_columns T hs ht hm) (by norm_num))

end

/-!
## Weighted column norms and errors in thermal averages
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Mean square column norm on the full thermal state. -/
def thermalSq (p : ℕ) (A : H →L[ℂ] H) : ℝ := (T.pair p 0 0 A).re

theorem thermalSq_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun i => T.mass p i * ‖A (T.basis i)‖ ^ 2) (thermalSq T p A) :=
  columns_sum T hp A

theorem thermalSq_weights (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (T.weight p 0 0 A) (thermalSq T p A) :=
  (T.lehmann (by simpa using hp) A).1

theorem thermalSq_nonneg (hp : 0 < p) (A : H →L[ℂ] H) : 0 ≤ thermalSq T p A :=
  (thermalSq_weights T hp A).tsum_eq ▸ tsum_nonneg (T.weight_nonneg hp 0 0 A)

theorem thermalSq_le (hp : 0 < p) (A : H →L[ℂ] H) : thermalSq T p A ≤ ‖A‖^2 := by
  simpa only [one_mul] using hasSum_le (fun i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (show ‖A (T.basis i)‖ ≤ ‖A‖ from
      (A.le_opNorm _).trans (by rw [T.basis.orthonormal.norm_eq_one, mul_one])) 2)
      (T.mass_nonneg hp i)) (thermalSq_sum T hp A) ((T.hasSum_mass hp).mul_right (‖A‖^2))

theorem thermalSq_product (hp : 0 < p) (A B : H →L[ℂ] H) :
    thermalSq T p (A*B) ≤ ‖A‖^2 * thermalSq T p B := by
  refine hasSum_le (fun i => ?_) (thermalSq_sum T hp (A*B))
    ((thermalSq_sum T hp B).mul_left (‖A‖^2))
  rw [mul_apply_eq_comp, mul_left_comm (‖A‖^2)]
  apply mul_le_mul_of_nonneg_left _ (T.mass_nonneg hp _)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (A.le_opNorm (B (T.basis i))) 2

theorem triangle_sq {X : Type*} [SeminormedAddCommGroup X] (x y : X)
    {u : ℝ} (hu : 0 < u) :
    ‖x + y‖^2 ≤ (1+u)*‖x‖^2 + (1+u⁻¹)*‖y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  apply le_of_mul_le_mul_left _ hu
  field_simp
  nlinarith [sq_nonneg (u * ‖x‖ - ‖y‖)]

theorem thermalSq_add (hp : 0 < p) (A B : H →L[ℂ] H) {u : ℝ} (hu : 0 < u) :
    thermalSq T p (A+B) ≤ (1+u)*thermalSq T p A + (1+u⁻¹)*thermalSq T p B := by
  refine hasSum_le (fun i => ?_) (thermalSq_sum T hp _)
    (((thermalSq_sum T hp A).mul_left (1+u)).add ((thermalSq_sum T hp B).mul_left (1+u⁻¹)))
  rw [add_apply, mul_left_comm (1+u), mul_left_comm (1+u⁻¹), ← mul_add]
  exact mul_le_mul_of_nonneg_left (triangle_sq _ _ hu) (T.mass_nonneg hp _)

theorem thermalSq_double (hp : 0 < p) (A B : H →L[ℂ] H) :
    thermalSq T p (A+B) ≤ 2*thermalSq T p A + 2*thermalSq T p B := by
  simpa only [inv_one, one_add_one_eq_two] using thermalSq_add T hp A B one_pos

theorem thermalSq_neg (hp : 0 < p) (A : H →L[ℂ] H) : thermalSq T p (-A) = thermalSq T p A := by
  refine (thermalSq_sum T hp (-A)).unique ?_
  exact (thermalSq_sum T hp A).congr_fun (fun _ => by simp)

end

/-!
## Thermal error for a bounded insertion between two local factors
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Uniform two-sided control suffices for both adjoint insertions. -/
def residual (b c d : ℝ) : ℝ := b^2 * (2*(b^2*d) + 2*c^2)

theorem sandwich_thermal (hp : 0 < p) {U V C : H →L[ℂ] H}
    {b c d : ℝ} (hu : ‖U‖ ≤ b) (hv : ‖V‖ ≤ b)
    (hc : ‖V*C-C*V‖ ≤ c) (hd : thermalSq T p (C-1) ≤ d) :
    thermalSq T p (U*(C-1)*V) ≤ residual b c d := by
  rw [mul_assoc]
  refine (thermalSq_product T hp _ _).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) ?_ (thermalSq_nonneg T hp _) (sq_nonneg _))
  rw [show (C-1)*V = V*(C-1) + (C*V-V*C) by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel]
  have hn : ‖C*V-V*C‖ ≤ c := by rw [norm_sub_rev]; exact hc
  apply (thermalSq_double T hp _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left ((thermalSq_product T hp _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv 2) hd
      (thermalSq_nonneg T hp _) (sq_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((thermalSq_le T hp _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (by norm_num))

theorem sandwich_star (hp : 0 < p) {U V C : H →L[ℂ] H}
    {b c d : ℝ} (hu : ‖U‖ ≤ b) (hv : ‖V‖ ≤ b)
    (hc : ‖U*C-C*U‖ ≤ c) (hd : thermalSq T p (star C - 1) ≤ d) :
    thermalSq T p (star (U*(C-1)*V)) ≤ residual b c d := by
  rw [star_mul (U*(C-1)) V, star_mul U (C-1), star_sub, star_one, ← mul_assoc]
  refine sandwich_thermal T hp (by rwa [norm_star]) (by rwa [norm_star]) ?_ hd
  rw [← star_mul C U, ← star_mul U C, ← star_sub, norm_star, norm_sub_rev]
  exact hc

end

end TruthMines.ThermalPressure
