module

public import TruthMines.Results.EFunctions.Jets
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Closure and simultaneous denominators of arithmetic Taylor series -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Finset
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers clear_den)

variable {a b : Series}

lemma Arithmetic.add (ha : Arithmetic a) (hb : Arithmetic b) : Arithmetic (a+b) := by
  obtain ⟨H,h⟩ := ha
  obtain ⟨G,k⟩ := hb
  have hh := h.one
  have hg := k.one
  have he : 1 ≤ H*G := one_le_mul_of_one_le_of_one_le hh hg
  have hp : H*G ≤ 2*(H*G) := by linarith
  refine ⟨2*(H*G),he.trans hp,fun n => ?_,fun n => ?_⟩
  · rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add (h.norm n) (k.norm n)).trans ?_)
    calc
      _ ≤ (H*G)^(n+1) + (H*G)^(n+1) :=
        add_le_add (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hg) _)
          (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hh) _)
      _ ≤ _ := by
        rw [← two_mul, mul_pow (2 : ℝ) (H*G)]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  · obtain ⟨d,hd,hd',hdc⟩ := h.den n
    obtain ⟨e,he,he',hec⟩ := k.den n
    refine ⟨d*e,by positivity,?_,fun i hi => ?_⟩
    · rw [Nat.cast_mul]
      refine (mul_le_mul hd' he' (by positivity) (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hp _
    · rw [map_add, mul_add]
      exact integers.add_mem (hdc.scale (dvd_mul_right d e) i hi)
        (hec.scale (dvd_mul_left e d) i hi)

lemma Arithmetic.deriv (ha : Arithmetic a) : Arithmetic (derivative a) := by
  obtain ⟨H,h⟩ := ha
  have he (n : ℕ) : H^(n+1+1) ≤ (H^2)^(n+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.one (by omega)
  refine ⟨H^2,one_le_pow₀ h.one,fun n => ?_,fun n => ?_⟩
  · rw [jet_derivative]
    exact (h.norm _).trans (he n)
  · obtain ⟨d,hd,hd',hc⟩ := h.den (n+1)
    refine ⟨d,hd,hd'.trans (he n),fun i hi => ?_⟩
    rw [jet_derivative]
    exact hc _ (Nat.succ_le_succ hi)

lemma polynomial_data (p : Poly) :
    ∃ (d : ℕ) (H : ℝ), 0 < d ∧ 1 ≤ H ∧
      (∀ i, (d : ℚ) * jet i p ∈ integers) ∧ ∀ i, ‖jet i p‖ ≤ H := by
  let f (i : Fin (p.natDegree+1)) := jet i.val p
  obtain ⟨d,hd,h⟩ := clear_den f
  obtain ⟨H,hH⟩ := Finite.exists_le fun i => ‖f i‖
  refine ⟨d,max H 1,hd,le_max_right _ _,fun i => ?_,fun i => ?_⟩
  · by_cases hi : i ≤ p.natDegree
    · exact h ⟨i,Nat.lt_succ_of_le hi⟩
    · simp [jet_poly (lt_of_not_ge hi)]
  · by_cases hi : i ≤ p.natDegree
    · exact (hH ⟨i,Nat.lt_succ_of_le hi⟩).trans (le_max_left _ _)
    · rw [jet_poly (lt_of_not_ge hi), norm_zero]
      exact zero_le_one.trans (le_max_right _ _)

lemma arithmetic_poly (p : Poly) : Arithmetic p := by
  obtain ⟨d,H,hd,hH,hi,hn⟩ := polynomial_data p
  have h : 1 ≤ max H (d : ℝ) := hH.trans (le_max_left _ _)
  exact ⟨_,h,fun n => (hn n).trans ((le_max_left _ _).trans (le_self_pow₀ h (by omega))),
    fun n => ⟨d,hd,(le_max_right _ _).trans (le_self_pow₀ h (by omega)),fun i _ => hi i⟩⟩

lemma arithmetic_zero : Arithmetic 0 := by simpa using arithmetic_poly 0

lemma Arithmetic.smul (ha : Arithmetic a) (c : Poly) : Arithmetic (c • a) :=
  (arithmetic_poly c).mul ha

lemma arithmetic_sum {I : Type} {s : Finset I} {f : I → Series} (h : ∀ i ∈ s, Arithmetic (f i)) :
    Arithmetic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact arithmetic_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

structure FamilyHeight {I : Type} (a : I → Series) (H : ℝ) : Prop where
  one : 1 ≤ H
  norm : ∀ i n, ‖jet n (a i)‖ ≤ H^(n+1)
  den : ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ H^(n+1) ∧ ∀ i, Clears d n (a i)

theorem family_height {I : Type} [Fintype I] {f : I → Series} (ha : ∀ i, Arithmetic (f i)) :
    ∃ H, FamilyHeight f H := by
  choose h hh using ha
  obtain ⟨M,hM⟩ := Finite.exists_le h
  let H := max M 1
  let r := Fintype.card I
  have hp : 1 ≤ H := le_max_right _ _
  have he (i) := (hh i).mono ((hM i).trans (le_max_left M 1))
  have hl : H ≤ H^(r+1) := le_self_pow₀ hp (by omega)
  refine ⟨_,hp.trans hl,fun i => ((he i).mono hl).norm,fun n => ?_⟩
  choose d hd hb hc using fun i => (he i).den n
  refine ⟨∏ i, d i,prod_pos (fun i _ => hd i),?_,
    fun i => (hc i).scale (dvd_prod_of_mem _ (mem_univ i))⟩
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _i : I, H^(n+1) := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hb i)
    _ = (H^r)^(n+1) := by rw [prod_const, card_univ, ← pow_mul, mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp (by omega)) _

end TruthMines.EFunctions
