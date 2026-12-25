module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Three simultaneous linear tests on a unistochastic matrix of order three

The row and column sums leave four degrees of freedom. Move along a line in
the common kernel of the three tests until the triangle for the first two
rows degenerates. The two rows can then be realized with real signs, and
their cross product completes the matrix. This uses the order-three chain
link criterion (Bengtsson et al., arXiv:math/0402325, Eqs. (21)–(23)).
-/

public section

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds

open Matrix
open scoped ComplexConjugate

namespace Orthostochastic

private abbrev Table := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Tests := Table →ₗ[ℝ] ℝ × ℝ × ℝ

private theorem direction (L : Tests) :
    ∃ D : Table, L D = 0 ∧ (∀ i, ∑ j, D i j = 0) ∧ (∀ j, ∑ i, D i j = 0) ∧
      ∃ i j, (i = 0 ∨ i = 1) ∧ D i j < 0 := by
  let F : Table →ₗ[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ) :=
    { toFun := fun D => (L D, (∑ j, D 0 j, ∑ j, D 1 j), fun j => ∑ i, D i j)
      map_add' := by intros; simp [Finset.sum_add_distrib]; rfl
      map_smul' := by intros; simp [Finset.mul_sum]; funext j; simp [Finset.mul_sum] }
  have hk : LinearMap.ker F ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    norm_num [Module.finrank_matrix, Module.finrank_prod, Module.finrank_pi]
  obtain ⟨D, hD, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  replace hD := LinearMap.mem_ker.mp hD
  have hL : L D = 0 := congrArg Prod.fst hD
  have h₀ : ∑ j, D 0 j = 0 := congrArg (fun x => x.2.1.1) hD
  have h₁ : ∑ j, D 1 j = 0 := congrArg (fun x => x.2.1.2) hD
  have hc : ∀ j, ∑ i, D i j = 0 := congrFun (congrArg (fun x => x.2.2) hD)
  have hr : ∀ i, ∑ j, D i j = 0 := by
    have h : ∑ i, ∑ j, D i j = 0 := by
      rw [Finset.sum_comm (f := fun i j => D i j)]
      simp [hc]
    rw [Fin.sum_univ_three, h₀, h₁, zero_add, zero_add] at h
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h
  refine ⟨D, hL, hr, hc, ?_⟩
  by_contra! h
  apply hn
  have hz (i : Fin 3) (hi : i = 0 ∨ i = 1) (j : Fin 3) : D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h i k hi)).mp (hr i) j (Finset.mem_univ _)
  ext i j
  have hj := hc j
  rw [Fin.sum_univ_three, hz 0 (Or.inl rfl), hz 1 (Or.inr rfl), zero_add, zero_add] at hj
  fin_cases i
  · exact hz 0 (Or.inl rfl) j
  · exact hz 1 (Or.inr rfl) j
  · exact hj

private theorem firstZero {P D : Table} (hp : ∀ i j, 0 ≤ P i j)
    (hd : ∃ i j, (i = 0 ∨ i = 1) ∧ D i j < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∃ i j, (i = 0 ∨ i = 1) ∧ (P + t • D) i j = 0) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ i, (i = 0 ∨ i = 1) → ∀ j, 0 ≤ (P + s • D) i j := by
  let A := Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
    (p.1 = 0 ∨ p.1 = 1) ∧ D p.1 p.2 < 0)
  obtain ⟨i, j, hi, hij⟩ := hd
  have ha : A.Nonempty := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hij⟩⟩
  obtain ⟨⟨a, b⟩, hm, hmin⟩ := Finset.exists_min_image A
    (fun p => P p.1 p.2 / -D p.1 p.2) ha
  have ⟨hab, hneg⟩ : (a = 0 ∨ a = 1) ∧ D a b < 0 := (Finset.mem_filter.mp hm).2
  refine ⟨P a b / -D a b, div_nonneg (hp a b) (by linarith), ⟨a, b, hab, ?_⟩, ?_⟩
  · change P a b + P a b / -D a b * D a b = 0
    have := div_mul_cancel₀ (P a b) (neg_ne_zero.mpr hneg.ne)
    linarith
  · rintro s ⟨hs, hst⟩ u hu v
    change 0 ≤ P u v + s * D u v
    rcases lt_or_ge (D u v) 0 with huv | huv
    · have hle : s ≤ P u v / -D u v := hst.trans (hmin (u, v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, huv⟩))
      linarith [(le_div_iff₀ (neg_pos.mpr huv)).mp hle]
    · exact add_nonneg (hp u v) (mul_nonneg hs huv)

private noncomputable def link (P : Table) (j : Fin 3) :=
  Real.sqrt (P 0 j) * Real.sqrt (P 1 j)

private noncomputable def defect (P : Table) :=
  max (link P 0 - link P 1 - link P 2)
    (max (link P 1 - link P 2 - link P 0) (link P 2 - link P 0 - link P 1))

private theorem defect_nonneg {P : Table}
    (h : ∃ i j, (i = 0 ∨ i = 1) ∧ P i j = 0) : 0 ≤ defect P := by
  obtain ⟨i, j, hi, hij⟩ := h
  have hz : link P j = 0 := by rcases hi with rfl | rfl <;> simp [link, hij]
  unfold defect
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk] at hz <;>
    rw [le_max_iff, le_max_iff] <;> by_contra! h <;> linarith

private theorem signs {P : Table} (h : defect P = 0) :
    ∃ y : Fin 3 → ℝ, (∀ j, y j * y j = Real.sqrt (P 1 j) * Real.sqrt (P 1 j)) ∧
       (fun j => Real.sqrt (P 0 j)) ⬝ᵥ y = 0 := by
  unfold defect at h
  rcases max_choice (link P 0 - link P 1 - link P 2)
      (max (link P 1 - link P 2 - link P 0) (link P 2 - link P 0 - link P 1)) with e | e
  · rw [e] at h
    refine ⟨![Real.sqrt (P 1 0), -Real.sqrt (P 1 1), -Real.sqrt (P 1 2)], ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · simpa [dotProduct, Fin.sum_univ_three, link, sub_eq_add_neg] using h
  rw [e] at h
  rcases max_choice (link P 1 - link P 2 - link P 0) (link P 2 - link P 0 - link P 1) with f | f
  · rw [f] at h
    refine ⟨![-Real.sqrt (P 1 0), Real.sqrt (P 1 1), -Real.sqrt (P 1 2)], ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · simp [dotProduct, Fin.sum_univ_three]; unfold link at h; linarith
  · rw [f] at h
    refine ⟨![-Real.sqrt (P 1 0), -Real.sqrt (P 1 1), Real.sqrt (P 1 2)], ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · simp [dotProduct, Fin.sum_univ_three]; unfold link at h; linarith

private theorem realize {P : Table} (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1)
    (hp : ∀ i, (i = 0 ∨ i = 1) → ∀ j, 0 ≤ P i j) (h : defect P = 0) :
    ∃ O : Table, Oᵀ * O = 1 ∧ ∀ i j, O i j * O i j = P i j := by
  let x := fun j => Real.sqrt (P 0 j)
  obtain ⟨y, hy, hxy⟩ := signs h
  have hx (j) : x j * x j = P 0 j := Real.mul_self_sqrt (hp 0 (.inl rfl) j)
  have hy' (j) : y j * y j = P 1 j := (hy j).trans (Real.mul_self_sqrt (hp 1 (.inr rfl) j))
  have hxx : x ⬝ᵥ x = 1 := by simp only [dotProduct, hx, hr]
  have hyy : y ⬝ᵥ y = 1 := by simp only [dotProduct, hy', hr]
  change x ⬝ᵥ y = 0 at hxy
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  have hzx : (x ⨯₃ y) ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have hzy : (x ⨯₃ y) ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans (dot_cross_self _ _)
  let O : Table := Matrix.of ![x, y, x ⨯₃ y]
  have ho : O * Oᵀ = 1 := by
    ext i j
    change ![x, y, x ⨯₃ y] i ⬝ᵥ ![x, y, x ⨯₃ y] j = _
    fin_cases i <;> fin_cases j <;>
      simp [hxx, hyy, hxy, hyx, hzx, hzy, cross_dot_cross]
  have ht := mul_eq_one_comm.mp ho
  refine ⟨O, ht, ?_⟩
  intro i j
  fin_cases i
  · exact hx j
  · exact hy' j
  · have hh : ∑ k, O k j * O k j = 1 := by
      simpa only [mul_apply, transpose_apply, one_apply_eq] using congrArg (fun M => M j j) ht
    have hj := hc j
    rw [Fin.sum_univ_three] at hh hj
    have ox : O 0 j * O 0 j = P 0 j := hx j
    have oy : O 1 j * O 1 j = P 1 j := hy' j
    change O 2 j * O 2 j = P 2 j
    linarith

private theorem triangle {a b c : ℂ} (h : a + b + c = 0) : ‖a‖ - ‖b‖ - ‖c‖ ≤ 0 := by
  have he : a = -(b + c) := by linear_combination h
  rw [he, norm_neg]
  linarith [norm_add_le b c]

private theorem unitary_sums {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    (∀ i, ∑ j, ‖U i j‖ ^ 2 = 1) ∧ (∀ j, ∑ i, ‖U i j‖ ^ 2 = 1) := by
  have hU' := mul_eq_one_comm.mp hU
  constructor
  · intro i
    apply Complex.ofReal_injective
    simpa only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj',
      one_apply_eq, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun M => M i i) hU'
  · intro j
    apply Complex.ofReal_injective
    simpa only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      one_apply_eq, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun M => M j j) hU

private theorem initial {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : Uᴴ * U = 1) :
    let P : Table := Matrix.of fun i j => ‖U i j‖ ^ 2
    (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧ defect P ≤ 0 := by
  have hU' := mul_eq_one_comm.mp hU
  let z := fun j => U 0 j * conj (U 1 j)
  have hz : z 0 + z 1 + z 2 = 0 := by
    simpa [mul_apply, Fin.sum_univ_three, z, one_apply] using
      congrArg (fun M => M 0 1) hU'
  obtain ⟨hr, hc⟩ := unitary_sums hU
  refine ⟨hr, hc, ?_⟩
  · have hl (j) : link (Matrix.of fun i k => ‖U i k‖ ^ 2) j = ‖z j‖ := by
      simp [link, Real.sqrt_sq (norm_nonneg _), z]
    simp only [defect, hl, max_le_iff]
    exact ⟨triangle hz, triangle (a := z 1) (b := z 2) (c := z 0) (by linear_combination hz),
      triangle (a := z 2) (b := z 0) (c := z 1) (by linear_combination hz)⟩

/-- Any three real linear observations of the squared moduli of a unitary of
order three can be reproduced simultaneously by one real orthogonal matrix. -/
theorem three_tests {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : Uᴴ * U = 1)
    (L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧
      L (Matrix.of fun i j => O i j * O i j) = L (Matrix.of fun i j => ‖U i j‖ ^ 2) := by
  let P : Table := Matrix.of fun i j => ‖U i j‖ ^ 2
  obtain ⟨hr, hc, hinit⟩ := initial hU
  obtain ⟨D, hL, hdr, hdc, hd⟩ := direction L
  obtain ⟨t, ht, he, hp⟩ := firstZero (P := P) (fun i j => sq_nonneg _) hd
  have hcont : Continuous fun s : ℝ => defect (P + s • D) := by
    simp only [defect, link, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h₀ : defect (P + (0 : ℝ) • D) ≤ 0 := by simpa [P] using hinit
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc ht hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (defect (P + (0 : ℝ) • D)) (defect (P + t • D)) from
      ⟨h₀, defect_nonneg he⟩)
  have hr' (i) : ∑ j, (P + s • D) i j = 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hdr, mul_zero, add_zero]
    exact hr i
  have hc' (j) : ∑ i, (P + s • D) i j = 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hdc, mul_zero, add_zero]
    exact hc j
  obtain ⟨O, ho, heq⟩ := realize hr' hc' (hp s hs) hz
  have hO : (Matrix.of fun i j => O i j * O i j) = P + s • D := Matrix.ext heq
  refine ⟨O, ho, ?_⟩
  rw [hO, map_add, map_smul, hL, smul_zero, add_zero]

/-- For sizes one and two the entire table of squared moduli can be matched.
At size three the three measurements may be chosen arbitrarily. -/
theorem tests_of_level_le_two {r : ℕ} (hr : r ≤ 2)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hU : Uᴴ * U = 1)
    (L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) :
    ∃ O : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, Oᵀ * O = 1 ∧
      L (Matrix.of fun i j => O i j * O i j) = L (Matrix.of fun i j => ‖U i j‖ ^ 2) := by
  obtain ⟨hrow, hcol⟩ := unitary_sums hU
  interval_cases r
  · refine ⟨1, by simp, congrArg L ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simpa using (hrow 0).symm
  · let a := ‖U 0 0‖
    let b := ‖U 0 1‖
    let O : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; -b, a]
    have hn : a ^ 2 + b ^ 2 = 1 := by simpa [a, b, Fin.sum_univ_two] using hrow 0
    have hc : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hcol 0
    have hd : ‖U 0 1‖ ^ 2 + ‖U 1 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hcol 1
    refine ⟨O, ?_, congrArg L ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [O, mul_apply, Fin.sum_univ_two] <;> linarith
    · ext i j
      dsimp [a, b] at hn
      fin_cases i <;> fin_cases j <;> simp [O, a, b] <;> linarith
  · exact three_tests hU L

end Orthostochastic
end TruthMines.Results.BinaryCodeRateBounds
