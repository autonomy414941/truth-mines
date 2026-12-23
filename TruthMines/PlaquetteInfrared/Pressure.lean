module

public import TruthMines.PlaquetteInfrared.Transfer

/-!
# Free-end pressure comparison for ordered positive kernels

At fixed spatial size the loss is independent of time length. Its size
does not have to be estimated uniformly in the spatial box.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

namespace Step

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (S T : Step X)

/-- A free partition function with the same half weight at the two ends. -/
def Z (w : C(X, ℝ)) (n : ℕ) := Moment.m (pair μ) (S.op μ) w n

theorem pow_mono {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : X) :
    ((S.op μ)^n) f x ≤ ((S.op μ)^n) g x := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, op_apply, op_apply]
    have hc (q : C(X, ℝ)) : Integrable (fun y => S.k x y * q y) μ :=
      int_of_cont ((S.continuous continuous_const continuous_id).mul q.continuous)
    exact integral_mono (hc _) (hc _) fun y => mul_le_mul_of_nonneg_left (ih y) (S.pos x y).le

theorem Z_mono {f g : C(X, ℝ)} (hf : ∀ x, 0 < f x) (h : ∀ x, f x ≤ g x)
    (n : ℕ) : S.Z μ f n ≤ S.Z μ g n := by
  have hc (q : C(X, ℝ)) : Integrable (fun x => q x * ((S.op μ)^n) q x) μ :=
    int_of_cont (q.continuous.mul (ContinuousMap.continuous _))
  exact integral_mono (hc f) (hc g) fun x =>
    mul_le_mul (h x) (S.pow_mono μ h n x) (S.pow_pos μ hf n x).le ((hf x).le.trans (h x))

theorem Z_scale (w : C(X, ℝ)) (c : ℝ) (n : ℕ) :
    S.Z μ (c • w) n = c^2 * S.Z μ w n := by
  simp only [Z, Moment.m, map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc]

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_ratio (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y z, S.k x z * w y ≤ C * w x * S.k y z := by
  let r : X × X × X → ℝ := fun p =>
    (S.k p.1 p.2.2 * w p.2.1) / (w p.1 * S.k p.2.1 p.2.2)
  have h : Continuous r :=
    ((S.continuous continuous_fst (continuous_snd.comp continuous_snd)).mul
      (w.continuous.comp (continuous_fst.comp continuous_snd))).div
        ((w.continuous.comp continuous_fst).mul
          (S.continuous (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
      fun p => (mul_pos (hw _) (S.pos _ _)).ne'
  obtain ⟨A,hA⟩ := isCompact_range h |>.bddAbove
  refine ⟨max A 1, le_max_right .., fun x y z => ?_⟩
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos (hw _) (S.pos _ _))).mp
    ((hA (Set.mem_range_self (x,y,z))).trans (le_max_left ..))

theorem iterate_ratio {w : C(X, ℝ)} (hw : ∀ x, 0 < w x)
    {C : ℝ} (hc : 1 ≤ C) (hr : ∀ x y z, S.k x z * w y ≤ C * w x * S.k y z)
    (n : ℕ) (x y : X) :
    ((S.op μ)^n) w x * w y ≤ C * w x * ((S.op μ)^n) w y := by
  cases n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, mul_assoc]
    exact le_mul_of_one_le_left (mul_pos (hw _) (hw _)).le hc
  | succ n =>
    rw [pow_succ', Module.End.mul_apply, op_apply, op_apply, ← integral_mul_const,
      ← integral_const_mul]
    let v := ((S.op μ)^n) w
    have hi (a : X) : Integrable (fun z => S.k a z * v z) μ :=
      int_of_cont ((S.continuous continuous_const continuous_id).mul v.continuous)
    apply integral_mono ((hi x).mul_const _) ((hi y).const_mul _)
    intro z
    dsimp only
    rw [mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr x y z) (S.pow_pos μ hw n z).le

/-- Bounding the Rayleigh quotient change by endpoint comparison.
Integrating the squared ratio avoids any distinguished boundary point. -/
theorem endpoints {w v : C(X, ℝ)} (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    {C : ℝ} (hr : ∀ x y, v x * w y ≤ C * w x * v y) (n : ℕ) :
    T.Z μ v n * pair μ w w ≤ C^2 * T.Z μ w n * pair μ v v := by
  rw [pair_apply, pair_apply, ← integral_const_mul, ← integral_const_mul]
  have hi (f : C(X, ℝ)) (r : ℝ) : Integrable (fun x => r * (f x * f x)) μ :=
    int_of_cont (continuous_const.mul (f.continuous.mul f.continuous))
  apply integral_mono (hi _ _) (hi _ _)
  intro y
  have hp (x : X) : 0 < (w y • v) x := mul_pos (hw y) (hv x)
  have hb : T.Z μ (w y • v) n ≤ T.Z μ ((C * v y) • w) n := by
    apply T.Z_mono μ hp
    intro x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_comm (w y) (v x),
      mul_right_comm C (v y)]
    exact hr x y
  rw [Z_scale, Z_scale, mul_pow] at hb
  dsimp only
  nlinarith only [hb]

variable [T2Space X] [SecondCountableTopology X]

/-- An order decrease of strictly positive transfer kernels cannot raise
the exponential growth rate with free ends. -/
theorem pressure (ho : Gram fun x y => T.k x y - S.k x y)
    (w : C(X, ℝ)) (hw : ∀ x, 0 < w x) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, S.Z μ w n ≤ D * T.Z μ w n := by
  obtain ⟨C,hC,hr⟩ := S.exists_ratio w hw
  refine ⟨C^2, _root_.pow_pos (zero_lt_one.trans_le hC) _, fun n => ?_⟩
  let v := ((S.op μ)^n) w
  have hv : ∀ x, 0 < v x := S.pow_pos μ hw n
  exact Moment.compare (S.positive μ) (T.positive μ) (S.m_pos μ hw) n v rfl
    (T.m_pos μ hv) (S.ordered μ T ho v)
    (T.endpoints μ hw hv (S.iterate_ratio μ hw hC hr n) n)

end Step

end TruthMines.PlaquetteInfrared
