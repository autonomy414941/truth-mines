module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Insertion

/-!
# Thermal Lehmann representation and an intermediate-time estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- A transition between two energy states in the discrete-time
finite-temperature spectral representation. -/
def weight (p w n : ℕ) (A : H →L[ℂ] H) (ij : T.Index × T.Index) : ℝ :=
  T.value ij.1 ^ (p-(2*w+n)) / T.Z p * T.value ij.2 ^ n *
    ‖⟪T.basis ij.2, A (T.basis ij.1)⟫_ℂ‖ ^ 2

theorem weight_nonneg {p : ℕ} (hp : 0 < p) (w n : ℕ) (A : H →L[ℂ] H) :
    0 ≤ T.weight p w n A := by
  intro ij
  exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (T.nonneg _) _)
    (T.pos p hp).le) (pow_nonneg (T.nonneg _) _)) (sq_nonneg _)

theorem hasSum_weight_row (p w n : ℕ) (A : H →L[ℂ] H) (i : T.Index) :
    HasSum (fun j => (T.weight p w n A (i,j) : ℂ)) (T.row p w n A i) := by
  let x := A (T.basis i)
  refine ((T.basis.hasSum_inner_mul_inner x ((T.op ^ n) x)).mul_left
    ((T.value i ^ (p-(2*w+n)) / T.Z p : ℝ) : ℂ)).congr_fun fun j => ?_
  rw [← T.self_pow, T.op_pow_basis, inner_smul_left,
    ← inner_conj_symm x (T.basis j), Complex.conj_ofReal]
  unfold weight
  dsimp only [x]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- Finite-temperature Lehmann sum. Both energy indices are summed
unconditionally, including zero transfer eigenvalues and degeneracies. -/
theorem lehmann {p w n : ℕ} (h : 2*w+n < p) (A : H →L[ℂ] H) :
    HasSum (T.weight p w n A) (T.pair p w n A).re ∧
      ((T.pair p w n A).re : ℂ) = T.pair p w n A := by
  have hi (i : T.Index) :
      HasSum (fun j => T.weight p w n A (i,j)) (T.row p w n A i).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasSum (T.hasSum_weight_row p w n A i)
  have ho := Complex.reCLM.hasSum (T.hasSum_pair p w n h A)
  have hs : Summable (T.weight p w n A) := by
    refine (summable_prod_of_nonneg (T.weight_nonneg (by omega) w n A)).mpr
      ⟨fun i => (hi i).summable, ?_⟩
    simp_rw [(hi _).tsum_eq]
    exact ho.summable
  have hr : HasSum (T.weight p w n A) (T.pair p w n A).re := by
    rw [hs.hasSum_iff, hs.tsum_prod]
    simp_rw [(hi _).tsum_eq]
    exact ho.tsum_eq
  have hc := Complex.ofRealCLM.hasSum hr
  exact ⟨hr, (hc.prod_fiberwise (T.hasSum_weight_row p w n A)).unique (T.hasSum_pair p w n h A)⟩

theorem pair_eq_norm {p w n : ℕ} (h : 2*w+n < p) (A : H →L[ℂ] H) :
    T.pair p w n A = (‖T.pair p w n A‖ : ℂ) := by
  obtain ⟨hs, hreal⟩ := T.lehmann h A
  have hr := hs.nonneg (T.weight_nonneg (by omega) w n A)
  rw [← hreal, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem power_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {L n k : ℕ}
    (hn : n ≤ k) (hk : k ≤ L) :
    x ^ (L-n) * y ^ n ≤ x ^ L + x ^ (L-k) * y ^ k := by
  rcases le_total y x with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h n)
      (pow_nonneg hx (L-n)) using 1
    rw [← pow_add, Nat.sub_add_cancel (hn.trans hk)]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [show L-n = L-k+(k-n) by omega, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (k-n)) (pow_nonneg hy n)).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel hn]

/-- The correlator at any intermediate time is bounded by the sum
at the endpoints. This also controls a lag obtained by doubling a rounded
physical time without assuming convergence along perturbed sequences. -/
theorem pair_le_endpoints {p w n k : ℕ} (hn : n ≤ k) (hk : 2*w+k < p)
    (A : H →L[ℂ] H) :
    ‖T.pair p w n A‖ ≤ ‖T.pair p w 0 A‖ + ‖T.pair p w k A‖ := by
  have hz := T.pos p (by omega)
  have hs (r : ℕ) (hr : 2*w+r < p) :
      HasSum (T.weight p w r A) ‖T.pair p w r A‖ := by
    have h := (T.lehmann hr A).1
    rwa [T.pair_eq_norm hr A, Complex.ofReal_re] at h
  refine hasSum_le (fun ij => ?_) (hs n (by omega)) ((hs 0 (by omega)).add (hs k hk))
  dsimp only [weight]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [Nat.add_zero, pow_zero, mul_one, div_mul_eq_mul_div, ← add_div, Nat.sub_add_eq]
  exact div_le_div_of_nonneg_right (power_step (T.nonneg _) (T.nonneg _) hn (by omega)) hz.le

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

