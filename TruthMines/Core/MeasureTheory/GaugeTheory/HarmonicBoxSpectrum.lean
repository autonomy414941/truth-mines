module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBoxMatrix

/-! # Certified Hessian bounds on the explicit charged plane matrix -/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Spectrum

noncomputable def A (i j : I) : ℝ := get (row plane i) j
noncomputable def L (i j : I) : ℝ := get (row factor i) j

noncomputable def quadratic (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (A i j * x j)

private theorem residual (i j : I) :
    |100000000 * A i j + (if i = j then 240000000 else 0) -
      ∑ k, L i k * L j k| ≤ 50000 := by
  have h := verified i j
  simp only [valid, decide_eq_true_eq, beq_iff_eq, ← Fin.ext_iff,
    dot_eq _ _ (lengths i).1 (lengths j).1] at h
  unfold A L
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at h ⊢ <;> exact_mod_cast h

private theorem entry_bound (i j : I) (x : I → ℝ) :
    ∑ k, (x i * L i k) * (x j * L j k) ≤
    100000000 * (x i * (A i j * x j)) + (if i = j then 240000000 * x i ^ 2 else 0) +
    25000 * (x i ^ 2 + x j ^ 2) := by
  have h := mul_le_mul_of_nonneg_right (residual i j) (abs_nonneg (x i * x j))
  rw [← abs_mul] at h
  have hl : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x i|-|x j|), sq_abs (x i), sq_abs (x j)]
  have he : (∑ k, (x i * L i k) * (x j * L j k)) =
      (∑ k, L i k * L j k) * (x i * x j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  have hh := (abs_le.mp h).1
  by_cases e : i = j
  · subst j; simp only [ite_true] at hh ⊢; linarith only [hh,hl]
  · simp only [ite_eq_right e] at hh ⊢; linarith only [hh,hl]

theorem lower (x : I → ℝ) : -(303/125) * ∑ i, (x i)^2 ≤ quadratic x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entry_bound i j x
  have hp : 0 ≤ ∑ i, ∑ j, ∑ k, (x i * L i k) * (x j * L j k) := by
    simp_rw [show ∀ i, (∑ j, ∑ k, (x i * L i k) * (x j * L j k)) =
      ∑ k, ∑ j, (x i * L i k) * (x j * L j k) from fun _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  have ht := hp.trans h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, I, Nat.cast_ofNat] at ht
  unfold quadratic
  simp_rw [← Finset.mul_sum]
  linarith only [ht]


noncomputable def witness (i : I) : ℝ := get trial i

theorem witness_values :
    quadratic witness = -72 ∧ ∑ i, witness i ^ 2 = 36 := by
  obtain ⟨h, hn, ht, hp⟩ := trial_values
  rw [dot_eq trial trial ht ht] at hn
  rw [dot_eq trial _ ht (by rw [List.length_map,hp])] at h
  have get_map (i : I) : get (plane.map (fun r => dot r trial)) i =
      dot (row plane i) trial := by
    have hh : i.val < plane.length := by rw [hp]; exact i.isLt
    simp [get,row,hh]
  simp_rw [get_map, fun i => dot_eq _ _ (lengths i).2 ht] at h
  constructor
  · unfold quadratic witness A
    simp_rw [← Finset.mul_sum]
    exact_mod_cast h
  · unfold witness
    simp_rw [sq]
    exact_mod_cast hn

/-- Scaled by √2, the lowest transverse shift is n·(2√2−2) for n
transverse directions. In four dimensions a negative direction exists. -/
theorem four_negative :
    quadratic witness + 2*(2*Real.sqrt 2-2)*(∑ i, witness i ^ 2) < 0 := by
  rw [witness_values.1, witness_values.2]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Three transverse directions instead of two give a strict margin on the
entire shifted plane matrix. -/
theorem five_lower (x : I → ℝ) :
    (3/50) * (∑ i, x i ^ 2) ≤ quadratic x + 3*(2*Real.sqrt 2-2)*(∑ i, x i ^ 2) := by
  have h : 1414/1000 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have ht : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [lower x, mul_le_mul_of_nonneg_right h ht]

end TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Spectrum
