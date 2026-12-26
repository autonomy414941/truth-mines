module

public import TruthMines.Results.SparseGap.Halving
public import TruthMines.Results.SparseMahler.Multiplicity

/-!
# Relabeling the exponents of an integer polynomial

Normalize both coefficient lists by the same coefficient of maximal absolute
value. Its logarithmic contribution cancels when comparing the two measures.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real Core.NumberTheory.MahlerMeasure.LogKernel SparseMahler
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)

variable {ι : Type*} [Fintype ι] {a b : ι → ℕ} {c : ι → ℤ} {N : ℕ}

private def form (a : ι → ℕ) (c : ι → ℤ) := ∑ i, C (c i) * X^a i

private lemma form_ne (ha : Function.Injective a) {i : ι} (hi : c i ≠ 0) : form a c ≠ 0 := by
  classical
  have he : (form a c).coeff (a i) = c i := by
    simp [form,finsetSum_coeff,ha.eq_iff]
  intro hz
  exact hi (by rw [← he,hz,coeff_zero])

private lemma eval_scale (a : ι → ℕ) (c : ι → ℤ) (z : ℂ) (t : ℝ) :
    wave univ a (fun j ↦ z * c j) t = (C z * overC (form a c)).eval (turn t) := by
  simp only [wave, form, overC, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C,Int.coe_castRingHom,eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X,mul_sum,mul_assoc]

private lemma normalized_smoothing (ha : Function.Injective a) {i : ι} (hi : c i ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    let z := ((c i : ℂ))⁻¹
    |avg (smooth (r ^ Fintype.card ι) (wave univ a (fun j ↦ z * c j))) -
      2 * (log ‖z‖ + log (overC (form a c)).mahlerMeasure)| ≤ 72 * (Fintype.card ι : ℝ)^2 * r := by
  let z := ((c i : ℂ))⁻¹
  have hu : (c i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have hz : z ≠ 0 := inv_ne_zero hu
  have hp := overC_ne_zero (form_ne ha hi)
  have hc : 1 ≤ ‖z * (c i : ℂ)‖ := by rw [show z = _ from rfl,inv_mul_cancel₀ hu,norm_one]
  have h := smoothing_error (ha.injOn (s := (univ : Finset ι))) (mem_univ i) hc
    (mul_ne_zero (C_ne_zero.mpr hz) hp) (eval_scale a c z) hr hr'
  rw [← logMahlerMeasure_eq_log_MahlerMeasure,logMahlerMeasure_C_mul hz hp,
    logMahlerMeasure_eq_log_MahlerMeasure,card_univ] at h
  exact h

private lemma measure_match (ha : Function.Injective a) (hb : Function.Injective b)
    (h : Matches N a b) {i : ι} (hi : c i ≠ 0) (hm : ∀ j, ‖(c j : ℂ)‖ ≤ ‖(c i : ℂ)‖)
    {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hA : (r ^ Fintype.card ι)^2 + (Fintype.card ι : ℝ)^2 ≤ A) (hN : 0 < N) :
    |log (overC (form a c)).mahlerMeasure - log (overC (form b c)).mahlerMeasure| ≤
      72 * (Fintype.card ι : ℝ)^2 * r + A^2 / (N * (r ^ Fintype.card ι)^4) := by
  let z := ((c i : ℂ))⁻¹
  have hu : (c i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have hc (j) : ‖z * (c j : ℂ)‖ ≤ 1 := by
    rw [norm_mul, show z = _ from rfl,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hu),mul_one]
    exact hm j
  have ht := smooth_match h (c := fun j ↦ z * c j) hc (pow_pos hr _) hA hN
  have h1 := normalized_smoothing ha hi hr hr'
  have h2 := normalized_smoothing hb hi hr hr'
  dsimp only [z] at ht h1 h2
  rw [abs_le] at ht h1 h2 ⊢
  constructor <;> linarith

theorem relabel {P : ℤ[X]} (hp : P ≠ 0) (hN : 0 < N)
    {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hA : (r ^ #P.support)^2 + (#P.support : ℝ)^2 ≤ A) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 2*(4*N)^#P.support ∧
      |log (overC P).mahlerMeasure - log (overC Q).mahlerMeasure| ≤
        72 * (#P.support : ℝ)^2 * r + A^2 / (N * (r ^ #P.support)^4) := by
  classical
  let a : P.support → ℕ := Subtype.val
  let c : P.support → ℤ := fun i ↦ P.coeff i
  have ha : Function.Injective a := Subtype.val_injective
  obtain ⟨b,hb,hmatch,hd⟩ := compress a ha hN
  have hs : (univ : Finset P.support).Nonempty := by
    obtain ⟨j,hj⟩ := support_nonempty.mpr hp
    exact ⟨⟨j,hj⟩,mem_univ _⟩
  obtain ⟨i,_,hm⟩ := exists_max_image _ (fun j ↦ ‖(c j : ℂ)‖) hs
  have hi : c i ≠ 0 := mem_support_iff.mp i.property
  refine ⟨form b c,form_ne hb hi,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa using hd j)
  · have he : form a c = P := by
      unfold form a c
      rw [← attach_eq_univ]
      exact (sum_attach P.support fun j ↦ C (P.coeff j) * X^j).trans
        P.as_sum_support_C_mul_X_pow.symm
    have hh := measure_match ha hb hmatch hi (fun j ↦ hm j (mem_univ _)) hr hr'
      (A := A) (by simpa using hA) hN
    simpa only [he,Fintype.card_coe] using hh

end TruthMines.Results.SparseGap
