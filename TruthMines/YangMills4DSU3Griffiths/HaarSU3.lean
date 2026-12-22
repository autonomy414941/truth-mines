module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DSU3Griffiths.Model

/-!
# Elementary `SU(3)` Haar Matrix Integrals, Multi-Trace Sewing Calculus, and `ℤ₃` Flux Vanishing

Self-contained, representation-theory-free evaluation of exact `SU(3)` Haar integrals (without
Peter–Weyl or Weingarten imports):
- Entrywise fundamental Haar covariance
  `∫ g : SU3, g_{i j} * star(g_{k l}) dμ = (1 / 3) δ_{i k} δ_{j l}` proved directly from signed
  diagonal reflections and cyclic permutations in `SU(3)`;
- Trace-sewing and trace-splitting identities
  `∫ Tr(A g) Tr(g⁻¹ B) dμ = (1 / 3) Tr(A B)` and `∫ Tr(A g B g⁻¹) dμ = (1 / 3) Tr(A) Tr(B)`;
- Exact determinant-transposition sign law
  `∫ g : SU3, Tr(g) * Tr(g²) dμ = -1` proved from the `3 × 3` adjugate identity
  `Tr(g²) = Tr(g)² - 2 Tr(g⁻¹)` on `SU(3)`, signed permutations of `∫ det(g) dμ = 1`, and phase
  cancellation of `g_{i i}³`;
- Product-Haar `ℤ₃` single-link flux vanishing, single-link conditional Fubini integration, and
  certifiable multi-trace merge/split reduction on `GaugeConfig3 M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Symmetry Elements in `SU(3)` and Entrywise Haar Covariance -/

/-- Diagonal reflection in `SU(3)` fixing index `i₀` (`+1`) and negating the other two (`-1`). -/
def diagSign3 (i₀ : Fin 3) : SU3 :=
  ⟨Matrix.diagonal (fun a : Fin 3 => if a = i₀ then (1 : ℂ) else -1), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases i₀ <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.diagonal]
    · rw [Matrix.det_diagonal]
      fin_cases i₀ <;> simp [Fin.prod_univ_three]⟩

/-- Even 3-cycle permutation matrix `(0 1 2) ∈ SU(3)` with entries `P_{a, a+1} = 1`. -/
def cycle3Mat : SU3 :=
  ⟨Matrix.of (fun a b : Fin 3 => if b = a + 1 then (1 : ℂ) else 0), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

private theorem continuous_su3_entry (i j : Fin 3) :
    Continuous (fun g : SU3 => g.1 i j) := by
  have hentry : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) := by
    change Continuous (fun M : Fin 3 → Fin 3 → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact hentry.comp continuous_subtype_val

theorem integral_su3_entry_mul_conj_of_row_ne {i k : Fin 3} (hik : i ≠ k) (j l : Fin 3) :
    (∫ g : SU3, g.1 i j * star (g.1 k l) ∂(sunHaar 3)) = 0 := by
  set I : ℂ := ∫ g : SU3, g.1 i j * star (g.1 k l) ∂(sunHaar 3)
  have hshift : (∫ g : SU3, ((diagSign3 i * g).1 i j) * star ((diagSign3 i * g).1 k l) ∂(sunHaar 3)) =
      I :=
    integral_mul_left_eq_self (fun g : SU3 => g.1 i j * star (g.1 k l)) (diagSign3 i)
  have hpt : ∀ g : SU3,
      ((diagSign3 i * g).1 i j) * star ((diagSign3 i * g).1 k l) =
        -(g.1 i j * star (g.1 k l)) := by
    intro g
    have h1 : (diagSign3 i * g).1 i j = g.1 i j := by
      change (Matrix.diagonal (fun a : Fin 3 => if a = i then (1 : ℂ) else -1) * g.1) i j = g.1 i j
      rw [Matrix.diagonal_mul]
      simp
    have h2 : (diagSign3 i * g).1 k l = -g.1 k l := by
      change (Matrix.diagonal (fun a : Fin 3 => if a = i then (1 : ℂ) else -1) * g.1) k l =
        -g.1 k l
      rw [Matrix.diagonal_mul]
      simp [hik.symm]
    rw [h1, h2, star_neg, mul_neg]
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  have h2 : (2 : ℂ) * I = 0 := by
    calc
      (2 : ℂ) * I = I - (-I) := by ring
      _ = I - I := by rw [hshift]
      _ = 0 := sub_self I
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem integral_su3_entry_mul_conj_of_col_ne (i k : Fin 3) {j l : Fin 3} (hjl : j ≠ l) :
    (∫ g : SU3, g.1 i j * star (g.1 k l) ∂(sunHaar 3)) = 0 := by
  set I : ℂ := ∫ g : SU3, g.1 i j * star (g.1 k l) ∂(sunHaar 3)
  have hshift : (∫ g : SU3, ((g * diagSign3 j).1 i j) * star ((g * diagSign3 j).1 k l) ∂(sunHaar 3)) =
      I :=
    integral_mul_right_eq_self (fun g : SU3 => g.1 i j * star (g.1 k l)) (diagSign3 j)
  have hpt : ∀ g : SU3,
      ((g * diagSign3 j).1 i j) * star ((g * diagSign3 j).1 k l) =
        -(g.1 i j * star (g.1 k l)) := by
    intro g
    have h1 : (g * diagSign3 j).1 i j = g.1 i j := by
      change (g.1 * Matrix.diagonal (fun a : Fin 3 => if a = j then (1 : ℂ) else -1)) i j = g.1 i j
      rw [Matrix.mul_diagonal]
      simp
    have h2 : (g * diagSign3 j).1 k l = -g.1 k l := by
      change (g.1 * Matrix.diagonal (fun a : Fin 3 => if a = j then (1 : ℂ) else -1)) k l =
        -g.1 k l
      rw [Matrix.mul_diagonal]
      simp [hjl.symm]
    rw [h1, h2, star_neg, mul_neg]
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  have h2 : (2 : ℂ) * I = 0 := by
    calc
      (2 : ℂ) * I = I - (-I) := by ring
      _ = I - I := by rw [hshift]
      _ = 0 := sub_self I
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem integral_su3_entry_mul_conj_diag (i j : Fin 3) :
    (∫ g : SU3, g.1 i j * star (g.1 i j) ∂(sunHaar 3)) = (1 / 3 : ℂ) := by
  let D : Fin 3 → ℂ := fun a => ∫ g : SU3, g.1 a j * star (g.1 a j) ∂(sunHaar 3)
  have hcyc : ∀ a : Fin 3, D (a + 1) = D a := by
    intro a
    dsimp only [D]
    have hshift := integral_mul_left_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 a j * star (g.1 a j)) cycle3Mat
    have hrow : ∀ g : SU3, (cycle3Mat * g).1 a j = g.1 (a + 1) j := by
      intro g
      change (∑ b : Fin 3, (if b = a + 1 then (1 : ℂ) else 0) * g.1 b j) = g.1 (a + 1) j
      simp
    simp_rw [hrow] at hshift
    exact hshift
  have h10 : D 1 = D 0 := by simpa using hcyc 0
  have h21 : D 2 = D 1 := by simpa using hcyc 1
  have hsum : D 0 + D 1 + D 2 = 1 := by
    have hint : ∀ a : Fin 3, Integrable (fun g : SU3 => g.1 a j * star (g.1 a j)) (sunHaar 3) :=
      fun a => ((continuous_su3_entry a j).mul (continuous_su3_entry a j).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have htot : ∑ a : Fin 3, D a =
        ∫ g : SU3, (∑ a : Fin 3, g.1 a j * star (g.1 a j)) ∂(sunHaar 3) := by
      dsimp only [D]
      exact (integral_finsetSum Finset.univ fun a _ => hint a).symm
    have hcol : ∀ g : SU3, ∑ a : Fin 3, g.1 a j * star (g.1 a j) = 1 := by
      intro g
      have hU := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
      simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h1
      simpa only [mul_comm] using h1
    simp_rw [hcol] at htot
    have h1 : (∫ _g : SU3, (1 : ℂ) ∂(sunHaar 3)) = 1 := by
      simp [Measure.real, measure_univ]
    rw [h1, Fin.sum_univ_three] at htot
    exact htot
  have hD0 : D 0 = (1 / 3 : ℂ) := by
    rw [h21, h10] at hsum
    linear_combination hsum / 3
  fin_cases i
  · exact hD0
  · exact h10.trans hD0
  · exact (h21.trans h10).trans hD0

/-- Exact fundamental `SU(3)` Haar covariance:
`∫_{SU(3)} g_{i j} * star(g_{k l}) dμ = (1 / 3) δ_{i k} δ_{j l}`. -/
theorem integral_su3_entry_mul_conj (i j k l : Fin 3) :
    (∫ g : SU3, g.1 i j * star (g.1 k l) ∂(sunHaar 3)) =
      if i = k ∧ j = l then (1 / 3 : ℂ) else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact integral_su3_entry_mul_conj_diag i j
  · by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h' => h ⟨rfl, h'⟩
      exact integral_su3_entry_mul_conj_of_col_ne i i hjl
    · exact integral_su3_entry_mul_conj_of_row_ne hik j l

/-! ## Section 2: Trace-Sewing, Trace-Splitting, and Determinant-Permutation Sign Integral -/

private theorem su3_inv_apply (g : SU3) (k l : Fin 3) :
    (g⁻¹).1 k l = star (g.1 l k) := by
  change (star g.1) k l = star (g.1 l k)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

/-- Trace-sewing identity on `SU(3)`:
`∫ g : SU3, Tr(A g) * Tr(g⁻¹ B) dμ = (1 / 3) Tr(A B)`. -/
theorem integral_su3_trace_mul_trace_inv (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (∫ g : SU3, (A * g.1).trace * ((g⁻¹).1 * B).trace ∂(sunHaar 3)) =
      (1 / 3 : ℂ) * (A * B).trace := by
  have hexp : ∀ g : SU3,
      (A * g.1).trace * ((g⁻¹).1 * B).trace =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (A i j * B k l) * (g.1 j i * star (g.1 k l)) := by
    intro g
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, su3_inv_apply,
      Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  have hint : ∀ i j k l : Fin 3,
      Integrable (fun g : SU3 => (A i j * B k l) * (g.1 j i * star (g.1 k l))) (sunHaar 3) :=
    fun i j k l =>
      (continuous_const.mul ((continuous_su3_entry j i).mul
        (continuous_su3_entry k l).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun l _ => hint i j k l]
  calc
    (∑ i : Fin 3, ∫ g : SU3, (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (A i j * B k l) * (g.1 j i * star (g.1 k l))) ∂(sunHaar 3))
      = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (A i j * B k l) * (∫ g : SU3, g.1 j i * star (g.1 k l) ∂(sunHaar 3)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ =>
            integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact integral_const_mul _ _
    _ = (1 / 3 : ℂ) * (A * B).trace := by
        simp only [integral_su3_entry_mul_conj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fin.sum_univ_three]
        norm_num
        ring

/-- Trace-splitting identity on `SU(3)`:
`∫ g : SU3, Tr(A g B g⁻¹) dμ = (1 / 3) Tr(A) * Tr(B)`. -/
theorem integral_su3_trace_conj (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (∫ g : SU3, (A * g.1 * B * (g⁻¹).1).trace ∂(sunHaar 3)) =
      (1 / 3 : ℂ) * A.trace * B.trace := by
  have hexp : ∀ g : SU3,
      (A * g.1 * B * (g⁻¹).1).trace =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (A i j * B k l) * (g.1 j k * star (g.1 i l)) := by
    intro g
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, su3_inv_apply,
      Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  have hint : ∀ i j k l : Fin 3,
      Integrable (fun g : SU3 => (A i j * B k l) * (g.1 j k * star (g.1 i l))) (sunHaar 3) :=
    fun i j k l =>
      (continuous_const.mul ((continuous_su3_entry j k).mul
        (continuous_su3_entry i l).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun l _ => hint i j k l]
  calc
    (∑ i : Fin 3, ∫ g : SU3, (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (A i j * B k l) * (g.1 j k * star (g.1 i l))) ∂(sunHaar 3))
      = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (A i j * B k l) * (∫ g : SU3, g.1 j k * star (g.1 i l) ∂(sunHaar 3)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ =>
            integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact integral_const_mul _ _
    _ = (1 / 3 : ℂ) * A.trace * B.trace := by
        simp only [integral_su3_entry_mul_conj, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_three]
        norm_num
        ring

/-- Phase matrix `diag(i, -i, 1)` (cyclicly shifted so `i₀` carries `i`) in `SU(3)`. -/
def diagI3 (i₀ : Fin 3) : SU3 :=
  ⟨Matrix.diagonal (fun a : Fin 3 =>
      if a = i₀ then Complex.I else if a = i₀ + 1 then -Complex.I else 1), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases i₀ <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.diagonal]
    · rw [Matrix.det_diagonal]
      fin_cases i₀ <;> simp [Fin.prod_univ_three]⟩

/-- Signed transposition swapping `1 ↔ 2` and negating `0`: `(c₀, c₁, c₂) ↦ (-c₀, c₂, c₁) ∈ SU(3)`. -/
def signedSwap12Mat : SU3 :=
  ⟨!![(-1 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

/-- Signed transposition swapping `0 ↔ 2` and negating `1`: `∈ SU(3)`. -/
def signedSwap02Mat : SU3 :=
  ⟨!![(0 : ℂ), 0, 1; 0, -1, 0; 1, 0, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

/-- Signed transposition swapping `0 ↔ 1` and negating `2`: `∈ SU(3)`. -/
def signedSwap01Mat : SU3 :=
  ⟨!![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, -1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

private theorem su3_adjugate_eq_inv (g : SU3) :
    Matrix.adjugate g.1 = (g⁻¹).1 := by
  have hdet : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hadj : g.1 * Matrix.adjugate g.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = (1 : SU3).1
    rw [inv_mul_cancel]
  calc
    Matrix.adjugate g.1 = ((g⁻¹).1 * g.1) * Matrix.adjugate g.1 := by rw [hinv, Matrix.one_mul]
    _ = (g⁻¹).1 * (g.1 * Matrix.adjugate g.1) := by rw [Matrix.mul_assoc]
    _ = (g⁻¹).1 := by rw [hadj, Matrix.mul_one]

private theorem su3_trace_sq_identity (g : SU3) :
    (g.1 * g.1).trace = g.1.trace ^ 2 - 2 * (g⁻¹).1.trace := by
  rw [← su3_adjugate_eq_inv]
  have hpoly : ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
      A.trace ^ 2 - (A * A).trace = 2 * (Matrix.adjugate A).trace := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  linear_combination -(hpoly g.1)

private theorem integral_su3_diag_cubed_eq_zero (i : Fin 3) :
    (∫ g : SU3, g.1 i i ^ 3 ∂(sunHaar 3)) = 0 := by
  set I : ℂ := ∫ g : SU3, g.1 i i ^ 3 ∂(sunHaar 3)
  have hshift : (∫ g : SU3, ((diagI3 i * g).1 i i) ^ 3 ∂(sunHaar 3)) = I :=
    integral_mul_left_eq_self (fun g : SU3 => g.1 i i ^ 3) (diagI3 i)
  have hpt : ∀ g : SU3, ((diagI3 i * g).1 i i) ^ 3 = (-Complex.I) * (g.1 i i ^ 3) := by
    intro g
    have h1 : (diagI3 i * g).1 i i = Complex.I * g.1 i i := by
      change (Matrix.diagonal (fun a : Fin 3 =>
        if a = i then Complex.I else if a = i + 1 then -Complex.I else 1) * g.1) i i = _
      rw [Matrix.diagonal_mul]
      simp
    rw [h1, mul_pow]
    have hi3 : Complex.I ^ 3 = -Complex.I := by
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by simp [Complex.I_sq]
    rw [hi3]
  simp_rw [hpt] at hshift
  rw [integral_const_mul] at hshift
  have hne : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  have hmul : (1 + Complex.I) * I = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hmul).resolve_left hne

private theorem integral_su3_diag_sq_mul_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    (∫ g : SU3, g.1 i i ^ 2 * g.1 j j ∂(sunHaar 3)) = 0 := by
  set I : ℂ := ∫ g : SU3, g.1 i i ^ 2 * g.1 j j ∂(sunHaar 3)
  have hshift : (∫ g : SU3, ((diagSign3 i * g).1 i i) ^ 2 * ((diagSign3 i * g).1 j j) ∂(sunHaar 3)) =
      I :=
    integral_mul_left_eq_self (fun g : SU3 => g.1 i i ^ 2 * g.1 j j) (diagSign3 i)
  have hpt : ∀ g : SU3,
      ((diagSign3 i * g).1 i i) ^ 2 * ((diagSign3 i * g).1 j j) =
        -(g.1 i i ^ 2 * g.1 j j) := by
    intro g
    have h1 : (diagSign3 i * g).1 i i = g.1 i i := by
      change (Matrix.diagonal (fun a : Fin 3 => if a = i then (1 : ℂ) else -1) * g.1) i i = _
      rw [Matrix.diagonal_mul]; simp
    have h2 : (diagSign3 i * g).1 j j = -g.1 j j := by
      change (Matrix.diagonal (fun a : Fin 3 => if a = i then (1 : ℂ) else -1) * g.1) j j = _
      rw [Matrix.diagonal_mul]; simp [hij.symm]
    rw [h1, h2]; ring
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem integral_su3_trace_cubed :
    (∫ g : SU3, g.1.trace ^ 3 ∂(sunHaar 3)) = 1 := by
  set J : ℂ := ∫ g : SU3, g.1 0 0 * g.1 1 1 * g.1 2 2 ∂(sunHaar 3)
  have hc3 := continuous_su3_entry
  have hJ_cyc1 : (∫ g : SU3, g.1 0 2 * g.1 1 0 * g.1 2 1 ∂(sunHaar 3)) = J := by
    have hs := integral_mul_right_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 0 0 * g.1 1 1 * g.1 2 2) cycle3Mat
    have hp : ∀ g : SU3,
        (g * cycle3Mat).1 0 0 * (g * cycle3Mat).1 1 1 * (g * cycle3Mat).1 2 2 =
          g.1 0 2 * g.1 1 0 * g.1 2 1 := by
      intro g
      change (g.1 * cycle3Mat.1) 0 0 * (g.1 * cycle3Mat.1) 1 1 * (g.1 * cycle3Mat.1) 2 2 = _
      simp [cycle3Mat, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hp] at hs; exact hs
  have hJ_cyc2 : (∫ g : SU3, g.1 0 1 * g.1 1 2 * g.1 2 0 ∂(sunHaar 3)) = J := by
    have hs := integral_mul_right_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 0 2 * g.1 1 0 * g.1 2 1) cycle3Mat
    have hp : ∀ g : SU3,
        (g * cycle3Mat).1 0 2 * (g * cycle3Mat).1 1 0 * (g * cycle3Mat).1 2 1 =
          g.1 0 1 * g.1 1 2 * g.1 2 0 := by
      intro g
      change (g.1 * cycle3Mat.1) 0 2 * (g.1 * cycle3Mat.1) 1 0 * (g.1 * cycle3Mat.1) 2 1 = _
      simp [cycle3Mat, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hp] at hs; exact hs.trans hJ_cyc1
  have hJ_sw12 : (∫ g : SU3, g.1 0 0 * g.1 1 2 * g.1 2 1 ∂(sunHaar 3)) = -J := by
    have hs := integral_mul_right_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 0 0 * g.1 1 1 * g.1 2 2) signedSwap12Mat
    have hp : ∀ g : SU3,
        (g * signedSwap12Mat).1 0 0 * (g * signedSwap12Mat).1 1 1 * (g * signedSwap12Mat).1 2 2 =
          -(g.1 0 0 * g.1 1 2 * g.1 2 1) := by
      intro g
      change (g.1 * signedSwap12Mat.1) 0 0 * (g.1 * signedSwap12Mat.1) 1 1 *
          (g.1 * signedSwap12Mat.1) 2 2 = _
      simp [signedSwap12Mat, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hp] at hs; rw [integral_neg] at hs
    linear_combination -hs
  have hJ_sw02 : (∫ g : SU3, g.1 0 2 * g.1 1 1 * g.1 2 0 ∂(sunHaar 3)) = -J := by
    have hs := integral_mul_right_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 0 0 * g.1 1 1 * g.1 2 2) signedSwap02Mat
    have hp : ∀ g : SU3,
        (g * signedSwap02Mat).1 0 0 * (g * signedSwap02Mat).1 1 1 * (g * signedSwap02Mat).1 2 2 =
          -(g.1 0 2 * g.1 1 1 * g.1 2 0) := by
      intro g
      change (g.1 * signedSwap02Mat.1) 0 0 * (g.1 * signedSwap02Mat.1) 1 1 *
          (g.1 * signedSwap02Mat.1) 2 2 = _
      simp [signedSwap02Mat, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hp] at hs; rw [integral_neg] at hs
    linear_combination -hs
  have hJ_sw01 : (∫ g : SU3, g.1 0 1 * g.1 1 0 * g.1 2 2 ∂(sunHaar 3)) = -J := by
    have hs := integral_mul_right_eq_self (μ := (sunHaar 3))
      (fun g : SU3 => g.1 0 0 * g.1 1 1 * g.1 2 2) signedSwap01Mat
    have hp : ∀ g : SU3,
        (g * signedSwap01Mat).1 0 0 * (g * signedSwap01Mat).1 1 1 * (g * signedSwap01Mat).1 2 2 =
          -(g.1 0 1 * g.1 1 0 * g.1 2 2) := by
      intro g
      change (g.1 * signedSwap01Mat.1) 0 0 * (g.1 * signedSwap01Mat.1) 1 1 *
          (g.1 * signedSwap01Mat.1) 2 2 = _
      simp [signedSwap01Mat, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hp] at hs; rw [integral_neg] at hs
    linear_combination -hs
  have h6J : (6 : ℂ) * J = 1 := by
    let detTerm : Fin 6 → SU3 → ℂ
      | 0, g => g.1 0 0 * g.1 1 1 * g.1 2 2
      | 1, g => g.1 0 1 * g.1 1 2 * g.1 2 0
      | 2, g => g.1 0 2 * g.1 1 0 * g.1 2 1
      | 3, g => -(g.1 0 0 * g.1 1 2 * g.1 2 1)
      | 4, g => -(g.1 0 1 * g.1 1 0 * g.1 2 2)
      | 5, g => -(g.1 0 2 * g.1 1 1 * g.1 2 0)
    have hdet_int : ∀ k : Fin 6, Integrable (detTerm k) (sunHaar 3) := by
      intro k
      have hcont : Continuous (detTerm k) := by
        fin_cases k <;> dsimp [detTerm]
        · exact ((hc3 0 0).mul (hc3 1 1)).mul (hc3 2 2)
        · exact ((hc3 0 1).mul (hc3 1 2)).mul (hc3 2 0)
        · exact ((hc3 0 2).mul (hc3 1 0)).mul (hc3 2 1)
        · exact (((hc3 0 0).mul (hc3 1 2)).mul (hc3 2 1)).neg
        · exact (((hc3 0 1).mul (hc3 1 0)).mul (hc3 2 2)).neg
        · exact (((hc3 0 2).mul (hc3 1 1)).mul (hc3 2 0)).neg
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdet1 : (∫ g : SU3, g.1.det ∂(sunHaar 3)) = 1 := by
      have hd : ∀ g : SU3, g.1.det = 1 := fun g => (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      simp_rw [hd]
      simp [Measure.real, measure_univ]
    have hdet_sum : ∀ g : SU3, g.1.det = ∑ k : Fin 6, detTerm k g := by
      intro g
      simp only [Matrix.det_fin_three, Fin.sum_univ_six, detTerm]
      ring
    simp_rw [hdet_sum] at hdet1
    rw [integral_finsetSum Finset.univ fun k _ => hdet_int k, Fin.sum_univ_six] at hdet1
    dsimp only [detTerm] at hdet1
    rw [integral_neg, integral_neg, integral_neg,
      hJ_cyc2, hJ_cyc1, hJ_sw12, hJ_sw01, hJ_sw02] at hdet1
    linear_combination hdet1
  have htr_sum : ∀ g : SU3,
      g.1.trace ^ 3 = ∑ p : Fin 3 × Fin 3 × Fin 3,
        g.1 p.1 p.1 * g.1 p.2.1 p.2.1 * g.1 p.2.2 p.2.2 := by
    intro g
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.trace, Matrix.diag_apply]
    ring
  have htr_int : ∀ p : Fin 3 × Fin 3 × Fin 3,
      Integrable (fun g : SU3 => g.1 p.1 p.1 * g.1 p.2.1 p.2.1 * g.1 p.2.2 p.2.2) (sunHaar 3) :=
    fun p => (((hc3 p.1 p.1).mul (hc3 p.2.1 p.2.1)).mul
      (hc3 p.2.2 p.2.2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [htr_sum]
  rw [integral_finsetSum Finset.univ fun p _ => htr_int p,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hc0 : ∀ i : Fin 3, (∫ g : SU3, g.1 i i * g.1 i i * g.1 i i ∂(sunHaar 3)) = 0 := by
    intro i
    have heq : (fun g : SU3 => g.1 i i * g.1 i i * g.1 i i) = fun g => g.1 i i ^ 3 := by
      funext g; ring
    rw [heq]; exact integral_su3_diag_cubed_eq_zero i
  have hs1 : ∀ {i j : Fin 3}, i ≠ j → (∫ g : SU3, g.1 i i * g.1 i i * g.1 j j ∂(sunHaar 3)) = 0 := by
    intro i j hij
    have heq : (fun g : SU3 => g.1 i i * g.1 i i * g.1 j j) = fun g => g.1 i i ^ 2 * g.1 j j := by
      funext g; ring
    rw [heq]; exact integral_su3_diag_sq_mul_eq_zero hij
  have hs2 : ∀ {i j : Fin 3}, i ≠ j → (∫ g : SU3, g.1 i i * g.1 j j * g.1 i i ∂(sunHaar 3)) = 0 := by
    intro i j hij
    have heq : (fun g : SU3 => g.1 i i * g.1 j j * g.1 i i) = fun g => g.1 i i ^ 2 * g.1 j j := by
      funext g; ring
    rw [heq]; exact integral_su3_diag_sq_mul_eq_zero hij
  have hs3 : ∀ {i j : Fin 3}, i ≠ j → (∫ g : SU3, g.1 j j * g.1 i i * g.1 i i ∂(sunHaar 3)) = 0 := by
    intro i j hij
    have heq : (fun g : SU3 => g.1 j j * g.1 i i * g.1 i i) = fun g => g.1 i i ^ 2 * g.1 j j := by
      funext g; ring
    rw [heq]; exact integral_su3_diag_sq_mul_eq_zero hij
  have hp_perm : ∀ a b c : Fin 3,
      ((fun g : SU3 => g.1 a a * g.1 b b * g.1 c c) =
        (fun g : SU3 => g.1 0 0 * g.1 1 1 * g.1 2 2)) →
      (∫ g : SU3, g.1 a a * g.1 b b * g.1 c c ∂(sunHaar 3)) = J := by
    intro a b c h; rw [h]
  have h021 : (∫ g : SU3, g.1 0 0 * g.1 2 2 * g.1 1 1 ∂(sunHaar 3)) = J :=
    hp_perm 0 2 1 (by funext g; ring)
  have h102 : (∫ g : SU3, g.1 1 1 * g.1 0 0 * g.1 2 2 ∂(sunHaar 3)) = J :=
    hp_perm 1 0 2 (by funext g; ring)
  have h120 : (∫ g : SU3, g.1 1 1 * g.1 2 2 * g.1 0 0 ∂(sunHaar 3)) = J :=
    hp_perm 1 2 0 (by funext g; ring)
  have h201 : (∫ g : SU3, g.1 2 2 * g.1 0 0 * g.1 1 1 ∂(sunHaar 3)) = J :=
    hp_perm 2 0 1 (by funext g; ring)
  have h210 : (∫ g : SU3, g.1 2 2 * g.1 1 1 * g.1 0 0 ∂(sunHaar 3)) = J :=
    hp_perm 2 1 0 (by funext g; ring)
  rw [hc0 0, hc0 1, hc0 2,
    hs1 (by decide : (0 : Fin 3) ≠ 1), hs1 (by decide : (0 : Fin 3) ≠ 2),
    hs1 (by decide : (1 : Fin 3) ≠ 0), hs1 (by decide : (1 : Fin 3) ≠ 2),
    hs1 (by decide : (2 : Fin 3) ≠ 0), hs1 (by decide : (2 : Fin 3) ≠ 1),
    hs2 (by decide : (0 : Fin 3) ≠ 1), hs2 (by decide : (0 : Fin 3) ≠ 2),
    hs2 (by decide : (1 : Fin 3) ≠ 0), hs2 (by decide : (1 : Fin 3) ≠ 2),
    hs2 (by decide : (2 : Fin 3) ≠ 0), hs2 (by decide : (2 : Fin 3) ≠ 1),
    hs3 (by decide : (0 : Fin 3) ≠ 1), hs3 (by decide : (0 : Fin 3) ≠ 2),
    hs3 (by decide : (1 : Fin 3) ≠ 0), hs3 (by decide : (1 : Fin 3) ≠ 2),
    hs3 (by decide : (2 : Fin 3) ≠ 0), hs3 (by decide : (2 : Fin 3) ≠ 1),
    h021, h102, h120, h201, h210]
  linear_combination h6J

/-- Exact `SU(3)` determinant-transposition sign law (`π = (1 2)(3) ∈ S₃`, `sgn(π) = -1`):
`∫_{SU(3)} Tr(g) * Tr(g²) dμ = -1`. -/
theorem integral_su3_trace_mul_trace_sq :
    (∫ g : SU3, g.1.trace * (g.1 * g.1).trace ∂(sunHaar 3)) = (-1 : ℂ) := by
  have hpt : ∀ g : SU3,
      g.1.trace * (g.1 * g.1).trace =
        g.1.trace ^ 3 - (2 : ℂ) * (g.1.trace * (g⁻¹).1.trace) := by
    intro g
    rw [su3_trace_sq_identity g]
    ring
  simp_rw [hpt]
  have hcont_tr : Continuous (fun g : SU3 => g.1.trace) :=
    continuous_subtype_val.matrix_trace
  have hcont_inv_tr : Continuous (fun g : SU3 => (g⁻¹).1.trace) :=
    (continuous_subtype_val.comp continuous_inv).matrix_trace
  have hi1 : Integrable (fun g : SU3 => g.1.trace ^ 3) (sunHaar 3) :=
    (hcont_tr.pow 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun g : SU3 => (2 : ℂ) * (g.1.trace * (g⁻¹).1.trace)) (sunHaar 3) :=
    ((hcont_tr.mul hcont_inv_tr).const_mul 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi1 hi2, integral_const_mul, integral_su3_trace_cubed]
  have hnorm2 : (∫ g : SU3, g.1.trace * (g⁻¹).1.trace ∂(sunHaar 3)) = 1 := by
    have h1 := integral_su3_trace_mul_trace_inv 1 1
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h1
    norm_num at h1
    exact h1
  rw [hnorm2]
  norm_num

/-! ## Section 3: Multi-Trace Integrals on `GaugeConfig3 M`, `ℤ₃` Flux Vanishing, and Sewing Rules -/

/-- Product of `SU(3)` holonomy traces `∏_{w ∈ words} Tr(U_w)` across a list of oriented link words. -/
def multiTrace {M : ℕ} (U : GaugeConfig3 M)
    (words : List (List (OrientedLink4D M))) : ℂ :=
  (words.map fun w => (loopHolonomy U w).1.trace).prod

theorem multiTrace_cons {M : ℕ} (U : GaugeConfig3 M)
    (w : List (OrientedLink4D M)) (rest : List (List (OrientedLink4D M))) :
    multiTrace U (w :: rest) = (loopHolonomy U w).1.trace * multiTrace U rest := rfl

theorem continuous_multiTrace {M : ℕ} (words : List (List (OrientedLink4D M))) :
    Continuous (fun U : GaugeConfig3 M => multiTrace U words) := by
  induction words with
  | nil =>
    simpa [multiTrace] using (continuous_const : Continuous (fun _ : GaugeConfig3 M => (1 : ℂ)))
  | cons w rest ih =>
    have hcons : (fun U : GaugeConfig3 M => multiTrace U (w :: rest)) =
        fun U => (loopHolonomy U w).1.trace * multiTrace U rest := by
      funext U; simp [multiTrace]
    rw [hcons]
    exact ((continuous_loopHolonomy w).subtype_val.matrix_trace).mul ih

/-- `ℤ₃` net winding of an oriented word `w` across link `e₀`. -/
def wordLinkFlux {M : ℕ} [DecidableEq (Link4D M)] (e₀ : Link4D M)
    (w : List (OrientedLink4D M)) : ZMod 3 :=
  (w.map fun oe => if oe.1 = e₀ then (if oe.2 then (1 : ZMod 3) else -1) else 0).sum

/-- Total `ℤ₃` net flux across link `e₀` summed over all words in `words`. -/
def totalLinkFlux {M : ℕ} [DecidableEq (Link4D M)] (e₀ : Link4D M)
    (words : List (List (OrientedLink4D M))) : ZMod 3 :=
  (words.map (wordLinkFlux e₀)).sum

private theorem stepHolonomy_centerTwist {M : ℕ} [DecidableEq (Link4D M)]
    (e₀ : Link4D M) (U : GaugeConfig3 M) (oe : OrientedLink4D M) :
    (stepHolonomy (Function.update (1 : GaugeConfig3 M) e₀ (centerPhase3 1) * U) oe).1 =
      omega3Pow (if oe.1 = e₀ then (if oe.2 then (1 : ZMod 3) else -1) else 0) •
        (stepHolonomy U oe).1 := by
  rcases oe with ⟨e, b⟩
  by_cases he : e = e₀
  · subst he
    cases b
    · simp only [stepHolonomy, Pi.mul_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [_root_.mul_inv_rev, centerPhase3_inv]
      change ((U e)⁻¹).1 * (omega3Pow (-1) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        omega3Pow (-1) • ((U e)⁻¹).1
      rw [Matrix.mul_smul, Matrix.mul_one]
    · simp only [stepHolonomy, Pi.mul_apply, Function.update_self, ↓reduceIte]
      change (omega3Pow 1 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (U e).1 =
        omega3Pow 1 • (U e).1
      rw [Matrix.smul_mul, Matrix.one_mul]
  · cases b <;>
      simp [stepHolonomy, he, Pi.mul_apply, omega3Pow_zero]

private theorem loopHolonomy_centerTwist {M : ℕ} [DecidableEq (Link4D M)]
    (e₀ : Link4D M) (U : GaugeConfig3 M) (w : List (OrientedLink4D M)) :
    (loopHolonomy (Function.update (1 : GaugeConfig3 M) e₀ (centerPhase3 1) * U) w).1 =
      omega3Pow (wordLinkFlux e₀ w) • (loopHolonomy U w).1 := by
  induction w with
  | nil =>
    simp [loopHolonomy, wordLinkFlux, omega3Pow_zero]
  | cons oe rest ih =>
    have hcons : ∀ V : GaugeConfig3 M,
        (loopHolonomy V (oe :: rest)).1 = (stepHolonomy V oe).1 * (loopHolonomy V rest).1 :=
      fun V => by simp [loopHolonomy]
    rw [hcons, hcons, stepHolonomy_centerTwist, ih, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← omega3Pow_add]
    simp [wordLinkFlux]

private theorem multiTrace_centerTwist {M : ℕ} [DecidableEq (Link4D M)]
    (e₀ : Link4D M) (U : GaugeConfig3 M) (words : List (List (OrientedLink4D M))) :
    multiTrace (Function.update (1 : GaugeConfig3 M) e₀ (centerPhase3 1) * U) words =
      omega3Pow (totalLinkFlux e₀ words) * multiTrace U words := by
  induction words with
  | nil =>
    simp [multiTrace, totalLinkFlux, omega3Pow_zero]
  | cons w rest ih =>
    rw [multiTrace_cons, multiTrace_cons, loopHolonomy_centerTwist, Matrix.trace_smul,
      smul_eq_mul, ih]
    have htf : totalLinkFlux e₀ (w :: rest) = wordLinkFlux e₀ w + totalLinkFlux e₀ rest := by
      simp [totalLinkFlux]
    rw [htf, omega3Pow_add]
    ring

/-- **Exact `ℤ₃` Center Link-Twist Vanishing Lemma**:
If any link `e₀ : Link4D M` carries non-zero `ℤ₃` net flux `totalLinkFlux e₀ words ≠ 0`, then
`∫ U, multiTrace U words ∂(configHaar3 M) = 0`. -/
theorem integral_multiTrace_eq_zero_of_flux_ne_zero {M : ℕ} [NeZero M]
    (e₀ : Link4D M) (words : List (List (OrientedLink4D M)))
    (hflux : totalLinkFlux e₀ words ≠ 0) :
    (∫ U : GaugeConfig3 M, multiTrace U words ∂(configHaar3 M)) = 0 := by
  set I : ℂ := ∫ U : GaugeConfig3 M, multiTrace U words ∂(configHaar3 M)
  let Z : GaugeConfig3 M := Function.update (1 : GaugeConfig3 M) e₀ (centerPhase3 1)
  have hshift : (∫ U : GaugeConfig3 M, multiTrace (Z * U) words ∂(configHaar3 M)) = I :=
    integral_mul_left_eq_self (fun U : GaugeConfig3 M => multiTrace U words) Z
  dsimp only [Z] at hshift
  simp_rw [multiTrace_centerTwist e₀ _ words] at hshift
  rw [integral_const_mul] at hshift
  have hne : omega3Pow (totalLinkFlux e₀ words) - 1 ≠ 0 := by
    intro h0
    exact hflux ((omega3Pow_eq_one_iff _).mp (sub_eq_zero.mp h0))
  have hmul : (omega3Pow (totalLinkFlux e₀ words) - 1) * I = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Single-link conditional Fubini decomposition on `configHaar3 M`. -/
theorem integral_configHaar3_eq_integral_update (M : ℕ) [NeZero M] (e₀ : Link4D M)
    {F : GaugeConfig3 M → ℂ} (hF : Continuous F) :
    (∫ U : GaugeConfig3 M, F U ∂(configHaar3 M)) =
      ∫ U : GaugeConfig3 M,
        (∫ g : SU3, F (Function.update U e₀ g) ∂(sunHaar 3)) ∂(configHaar3 M) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  let SingleSub := { e : Link4D M // e = e₀ }
  let RestSub := { e : Link4D M // ¬(e = e₀) }
  let _ : Unique SingleSub :=
    { default := ⟨e₀, rfl⟩
      uniq := fun ⟨_, h⟩ => Subtype.ext h }
  let μS : Measure (SingleSub → SU3) := Measure.pi fun _ => (sunHaar 3)
  let μR : Measure (RestSub → SU3) := Measure.pi fun _ => (sunHaar 3)
  have : IsProbabilityMeasure μS := by dsimp only [μS]; infer_instance
  have : IsProbabilityMeasure μR := by dsimp only [μR]; infer_instance
  let eSplit : GaugeConfig3 M ≃ᵐ ((SingleSub → SU3) × (RestSub → SU3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D M => SU3) (· = e₀)
  have hmp : MeasurePreserving eSplit (configHaar3 M) (μS.prod μR) := by
    dsimp only [configHaar3, configHaar, eSplit, μS, μR]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D M => (sunHaar 3)) (· = e₀)
  have hmp_uniq : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : SingleSub => SU3))
      μS (sunHaar 3) :=
    measurePreserving_piUnique (fun _ : SingleSub => (sunHaar 3))
  have hsymm_eq : ∀ (uS : SingleSub → SU3) (uR : RestSub → SU3),
      eSplit.symm (uS, uR) =
        Function.update (eSplit.symm (fun _ => 1, uR)) e₀ (uS ⟨e₀, rfl⟩) := by
    intro uS uR
    funext e
    by_cases he : e = e₀
    · subst he
      rw [Function.update_self]
      change (Equiv.piEquivPiSubtypeProd (· = e) (fun _ : Link4D M => SU3)).symm (uS, uR) e =
        uS ⟨e, rfl⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply]
    · rw [Function.update_of_ne he]
      change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D M => SU3)).symm (uS, uR) e =
        (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D M => SU3)).symm (fun _ => 1, uR) e
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, he]
  have hsymm_cont : Continuous eSplit.symm := by
    refine continuous_pi fun e => ?_
    by_cases he : e = e₀
    · let es : SingleSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SU3) × (RestSub → SU3) => eSplit.symm q e) =
          fun q => q.1 es := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D M => SU3)).symm q e = q.1 es
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, es]
      rw [hfn]; exact (continuous_apply es).comp continuous_fst
    · let er : RestSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SU3) × (RestSub → SU3) => eSplit.symm q e) =
          fun q => q.2 er := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D M => SU3)).symm q e = q.2 er
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, er]
      rw [hfn]; exact (continuous_apply er).comp continuous_snd
  have hupd_pair_cont : Continuous (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e₀ p.2) := by
    refine continuous_pi fun e => ?_
    by_cases he : e = e₀
    · subst he
      have hfn : (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e p.2 e) = Prod.snd := by
        funext p; simp
      rw [hfn]; exact continuous_snd
    · have hfn : (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e₀ p.2 e) =
          fun p => p.1 e := by
        funext p; simp [he]
      rw [hfn]; exact (continuous_apply e).comp continuous_fst
  let G : GaugeConfig3 M → ℂ := fun U => ∫ g : SU3, F (Function.update U e₀ g) ∂(sunHaar 3)
  have hG_cont : Continuous G := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := (sunHaar 3))
      (f := fun (U : GaugeConfig3 M) (g : SU3) => F (Function.update U e₀ g))
      (hF.comp hupd_pair_cont) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  rw [← hmp.symm.integral_comp' F, ← hmp.symm.integral_comp' G]
  have hintF : Integrable (fun q => F (eSplit.symm q)) (μS.prod μR) :=
    (hF.comp hsymm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintG : Integrable (fun q => G (eSplit.symm q)) (μS.prod μR) :=
    (hG_cont.comp hsymm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hintF, MeasureTheory.integral_prod_symm _ hintG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uR => ?_)
  have hG_const : ∀ uS : SingleSub → SU3,
      G (eSplit.symm (uS, uR)) = G (eSplit.symm (fun _ => 1, uR)) := by
    intro uS
    dsimp only [G]
    rw [hsymm_eq uS uR]
    congr 1; funext g
    rw [Function.update_idem]
  simp_rw [hG_const]
  rw [integral_const, probReal_univ, one_smul]
  dsimp only [G]
  have hfn : (fun uS : SingleSub → SU3 => F (eSplit.symm (uS, uR))) =
      fun uS =>
        F (Function.update (eSplit.symm (fun _ => 1, uR)) e₀
          (MeasurableEquiv.piUnique (fun _ : SingleSub => SU3) uS)) := by
    funext uS
    rw [hsymm_eq uS uR]
    rfl
  rw [hfn]
  exact hmp_uniq.integral_comp'
    (fun g : SU3 => F (Function.update (eSplit.symm (fun _ => 1, uR)) e₀ g))

theorem loopHolonomy_append {M : ℕ} (U : GaugeConfig3 M)
    (w₁ w₂ : List (OrientedLink4D M)) :
    loopHolonomy U (w₁ ++ w₂) = loopHolonomy U w₁ * loopHolonomy U w₂ := by
  simp [loopHolonomy, List.map_append, List.prod_append]

theorem loopHolonomy_update_of_not_mem {M : ℕ} (U : GaugeConfig3 M)
    (e₀ : Link4D M) (g : SU3) {w : List (OrientedLink4D M)}
    (hw : e₀ ∉ w.map Prod.fst) :
    loopHolonomy (Function.update U e₀ g) w = loopHolonomy U w := by
  induction w with
  | nil => rfl
  | cons oe rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    have hstep : stepHolonomy (Function.update U e₀ g) oe = stepHolonomy U oe := by
      rcases oe with ⟨e, b⟩
      have hne : e ≠ e₀ := Ne.symm hw.1
      cases b <;> simp [stepHolonomy, Function.update_of_ne hne]
    simp only [loopHolonomy, List.map_cons, List.prod_cons, hstep]
    exact congrArg (stepHolonomy U oe * ·) (ih hw.2)

theorem multiTrace_update_of_not_mem {M : ℕ} (U : GaugeConfig3 M)
    (e₀ : Link4D M) (g : SU3) {words : List (List (OrientedLink4D M))}
    (hwords : ∀ w ∈ words, e₀ ∉ w.map Prod.fst) :
    multiTrace (Function.update U e₀ g) words = multiTrace U words := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    rw [multiTrace_cons, multiTrace_cons,
      loopHolonomy_update_of_not_mem U e₀ g (hwords w List.mem_cons_self),
      ih (fun w' hw' => hwords w' (List.mem_cons_of_mem w hw'))]

/-- **Multi-Trace Merge Rule**: integrating out a link `e₀` occurring once as `(e₀, true)` at the
end of `A` and once as `(e₀, false)` at the start of `B` sews the two traces with factor `1 / 3`. -/
theorem integral_multiTrace_merge {M : ℕ} [NeZero M] (e₀ : Link4D M)
    (A B : List (OrientedLink4D M)) (rest : List (List (OrientedLink4D M)))
    (hA : e₀ ∉ A.map Prod.fst) (hB : e₀ ∉ B.map Prod.fst)
    (hrest : ∀ w ∈ rest, e₀ ∉ w.map Prod.fst) :
    (∫ U : GaugeConfig3 M,
        multiTrace U ((A ++ [(e₀, true)]) :: ((e₀, false) :: B) :: rest) ∂(configHaar3 M)) =
      (1 / 3 : ℂ) *
        ∫ U : GaugeConfig3 M, multiTrace U ((A ++ B) :: rest) ∂(configHaar3 M) := by
  rw [integral_configHaar3_eq_integral_update M e₀ (continuous_multiTrace _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hpt : ∀ g : SU3,
      multiTrace (Function.update U e₀ g) ((A ++ [(e₀, true)]) :: ((e₀, false) :: B) :: rest) =
        multiTrace U rest *
          (((loopHolonomy U A).1 * g.1).trace * ((g⁻¹).1 * (loopHolonomy U B).1).trace) := by
    intro g
    rw [multiTrace_cons, multiTrace_cons, multiTrace_update_of_not_mem U e₀ g hrest]
    have hw1 : loopHolonomy (Function.update U e₀ g) (A ++ [(e₀, true)]) =
        loopHolonomy U A * g := by
      rw [loopHolonomy_append, loopHolonomy_update_of_not_mem U e₀ g hA]
      simp [loopHolonomy, stepHolonomy]
    have hw2 : loopHolonomy (Function.update U e₀ g) ((e₀, false) :: B) =
        g⁻¹ * loopHolonomy U B := by
      change stepHolonomy (Function.update U e₀ g) (e₀, false) *
          loopHolonomy (Function.update U e₀ g) B = _
      rw [loopHolonomy_update_of_not_mem U e₀ g hB]
      simp [stepHolonomy]
    rw [hw1, hw2]
    change ((loopHolonomy U A).1 * g.1).trace *
        (((g⁻¹).1 * (loopHolonomy U B).1).trace * multiTrace U rest) = _
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_su3_trace_mul_trace_inv, multiTrace_cons, loopHolonomy_append]
  change multiTrace U rest * ((1 / 3 : ℂ) * ((loopHolonomy U A).1 * (loopHolonomy U B).1).trace) =
    (1 / 3 : ℂ) * (((loopHolonomy U A).1 * (loopHolonomy U B).1).trace * multiTrace U rest)
  ring

/-- **Multi-Trace Split Rule**: integrating out a link `e₀` occurring once as `(e₀, true)` and once
as `(e₀, false)` inside a single word `A ++ [(e₀, true)] ++ B ++ [(e₀, false)]` splits the trace
into `Tr(U_A) * Tr(U_B)` with factor `1 / 3`. -/
theorem integral_multiTrace_split {M : ℕ} [NeZero M] (e₀ : Link4D M)
    (A B : List (OrientedLink4D M)) (rest : List (List (OrientedLink4D M)))
    (hA : e₀ ∉ A.map Prod.fst) (hB : e₀ ∉ B.map Prod.fst)
    (hrest : ∀ w ∈ rest, e₀ ∉ w.map Prod.fst) :
    (∫ U : GaugeConfig3 M,
        multiTrace U ((A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) :: rest) ∂(configHaar3 M)) =
      (1 / 3 : ℂ) *
        ∫ U : GaugeConfig3 M, multiTrace U (A :: B :: rest) ∂(configHaar3 M) := by
  rw [integral_configHaar3_eq_integral_update M e₀ (continuous_multiTrace _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hpt : ∀ g : SU3,
      multiTrace (Function.update U e₀ g)
          ((A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) :: rest) =
        multiTrace U rest *
          ((loopHolonomy U A).1 * g.1 * (loopHolonomy U B).1 * (g⁻¹).1).trace := by
    intro g
    rw [multiTrace_cons, multiTrace_update_of_not_mem U e₀ g hrest]
    have hw : loopHolonomy (Function.update U e₀ g)
        (A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) =
        loopHolonomy U A * g * loopHolonomy U B * g⁻¹ := by
      rw [loopHolonomy_append, loopHolonomy_append, loopHolonomy_append,
        loopHolonomy_update_of_not_mem U e₀ g hA,
        loopHolonomy_update_of_not_mem U e₀ g hB]
      simp [loopHolonomy, stepHolonomy]
    rw [hw]
    change ((loopHolonomy U A).1 * g.1 * (loopHolonomy U B).1 * (g⁻¹).1).trace *
        multiTrace U rest = _
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_su3_trace_conj, multiTrace_cons, multiTrace_cons]
  ring

/-- **Final Seam-Loop Evaluation**: for any word `w₀ = (e₀, b₀) :: tail` whose head link `e₀`
does not recur in `tail`, `∫ U, Tr(U_{w₀}) * Tr(U_{w₀ ++ w₀}) ∂(configHaar3 M) = -1`. -/
theorem integral_multiTrace_seam_sq {M : ℕ} [NeZero M]
    (e₀ : Link4D M) (b₀ : Bool) (tail : List (OrientedLink4D M))
    (htail : e₀ ∉ tail.map Prod.fst) :
    (∫ U : GaugeConfig3 M,
        multiTrace U [((e₀, b₀) :: tail), (((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail))]
          ∂(configHaar3 M)) = (-1 : ℂ) := by
  rw [integral_configHaar3_eq_integral_update M e₀ (continuous_multiTrace _)]
  have hinner : ∀ U : GaugeConfig3 M,
      (∫ g : SU3,
        multiTrace (Function.update U e₀ g)
          [((e₀, b₀) :: tail), (((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail))] ∂(sunHaar 3)) =
        (-1 : ℂ) := by
    intro U
    set T : SU3 := loopHolonomy U tail
    have hpt : ∀ g : SU3,
        multiTrace (Function.update U e₀ g)
          [((e₀, b₀) :: tail), (((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail))] =
        let X : SU3 := (if b₀ then g else g⁻¹) * T
        X.1.trace * (X.1 * X.1).trace := by
      intro g
      have hw : loopHolonomy (Function.update U e₀ g) ((e₀, b₀) :: tail) =
          (if b₀ then g else g⁻¹) * T := by
        change stepHolonomy (Function.update U e₀ g) (e₀, b₀) *
            loopHolonomy (Function.update U e₀ g) tail = _
        rw [loopHolonomy_update_of_not_mem U e₀ g htail]
        cases b₀ <;> simp [stepHolonomy, T]
      simp only [multiTrace, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, loopHolonomy_append, hw]
      rfl
    simp_rw [hpt]
    let f0 : SU3 → ℂ := fun X => X.1.trace * (X.1 * X.1).trace
    cases b₀
    · change (∫ g : SU3, f0 (g⁻¹ * T) ∂(sunHaar 3)) = -1
      have hinv := MeasureTheory.integral_inv_eq_self (fun g : SU3 => f0 (g * T)) (sunHaar 3)
      rw [hinv, integral_mul_right_eq_self f0 T]
      exact integral_su3_trace_mul_trace_sq
    · change (∫ g : SU3, f0 (g * T) ∂(sunHaar 3)) = -1
      rw [integral_mul_right_eq_self f0 T]
      exact integral_su3_trace_mul_trace_sq
  simp_rw [hinner]
  simp [Measure.real, measure_univ]

end TruthMines.YangMills4DSU3Griffiths
