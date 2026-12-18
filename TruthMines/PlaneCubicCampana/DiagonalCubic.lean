-- SPDX-License-Identifier: MIT
import TruthMines.PlaneCubicCampana.Model

/-!
# Satisfiability and non-vacuity witness on `X₀³ + 2 X₁³ + 4 X₂³`

The diagonal plane cubic `D : X₀³ + 2 X₁³ + 4 X₂³ = 0 ⊂ ℙ²` (with primitive integer
coefficients `gcd(1, 2, 4) = 1`) is smooth over `ℚ̄` (`diagCubic_smooth`) and has no
`ℚ`-rational points by `2`-adic infinite descent (`diagCubic_no_rat_zeros`), hence in
particular no `ℚ`-rational flex tangent lines (`diagCubic_offFlexLines`).

Exhibiting the two projectively distinct primitive points `p₁ = [1 : 2 : 3]`
(`F(1, 2, 3) = 125 = 5³`) and `p₂ = [-1 : -4 : 1]` (`F(-1, -4, 1) = -125 = (-5)³`),
`diagCubic_campana_nonvacuous` certifies joint satisfiability and non-vacuity of all
predicates (`IsHomogeneous 3`, `SmoothCubic`, `ProjectiveSeparatedP2`, `IsPrimitiveP2`,
`SmallP2`, `IsMFull m` for both `m = 2` and `m = 3`, and `OffFlexLines`) appearing in the
headline theorem `plane_cubic_campana_upper`.
-/

open Finset MvPolynomial TruthMines.Core.NumberTheory.AdelicPlaceCharges
open scoped Classical
noncomputable section

namespace TruthMines.PlaneCubicCampana

/-- The primitive diagonal ternary cubic form `X₀³ + 2 X₁³ + 4 X₂³ ∈ ℤ[X₀, X₁, X₂]`. -/
def diagCubic : CubicForm :=
  X 0 ^ 3 + 2 * X 1 ^ 3 + 4 * X 2 ^ 3

lemma diagCubic_homogeneous : diagCubic.IsHomogeneous 3 := by
  have h0 : (X (0 : Fin 3) ^ 3 : CubicForm).IsHomogeneous 3 :=
    (isHomogeneous_X ℤ (0 : Fin 3)).pow 3
  have h1 : (C (2 : ℤ) * X (1 : Fin 3) ^ 3 : CubicForm).IsHomogeneous 3 :=
    ((isHomogeneous_X ℤ (1 : Fin 3)).pow 3).C_mul 2
  have h2 : (C (4 : ℤ) * X (2 : Fin 3) ^ 3 : CubicForm).IsHomogeneous 3 :=
    ((isHomogeneous_X ℤ (2 : Fin 3)).pow 3).C_mul 4
  simpa [diagCubic] using (h0.add h1).add h2

lemma diagCubic_smooth : SmoothCubic diagCubic := by
  intro u hu
  have hdiag : diagCubic = X 0 ^ 3 + C 2 * X 1 ^ 3 + C 4 * X 2 ^ 3 := by
    simp [diagCubic]
  ext j
  fin_cases j
  · have hj := hu 0
    have hpd : pderiv (0 : Fin 3) diagCubic = 3 * X 0 ^ 2 := by
      rw [hdiag, map_add, map_add, pderiv_C_mul, pderiv_C_mul]
      simp [Derivation.leibniz_pow, pderiv_X]
    rw [hpd, polyValue, map_mul, map_ofNat, map_pow, map_X, map_mul, map_ofNat,
      map_pow, eval_X] at hj
    have h3 : (3 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hj).resolve_left h3)
  · have hj := hu 1
    have hpd : pderiv (1 : Fin 3) diagCubic = 6 * X 1 ^ 2 := by
      rw [hdiag, map_add, map_add, pderiv_C_mul, pderiv_C_mul]
      simp [Derivation.leibniz_pow, pderiv_X]
      ring
    rw [hpd, polyValue, map_mul, map_ofNat, map_pow, map_X, map_mul, map_ofNat,
      map_pow, eval_X] at hj
    have h6 : (6 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hj).resolve_left h6)
  · have hj := hu 2
    have hpd : pderiv (2 : Fin 3) diagCubic = 12 * X 2 ^ 2 := by
      rw [hdiag, map_add, map_add, pderiv_C_mul, pderiv_C_mul]
      simp [Derivation.leibniz_pow, pderiv_X]
      ring
    rw [hpd, polyValue, map_mul, map_ofNat, map_pow, map_X, map_mul, map_ofNat,
      map_pow, eval_X] at hj
    have h12 : (12 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hj).resolve_left h12)

private lemma diagCubic_int_descent (n : ℕ) :
    ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hsum heq
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · exact h0
    have ha3_even : (2 : ℤ) ∣ a ^ 3 := ⟨-(b ^ 3 + 2 * c ^ 3), by linarith⟩
    obtain ⟨a₁, rfl⟩ := Int.prime_two.dvd_of_dvd_pow ha3_even
    have hb3_eq : b ^ 3 + 2 * c ^ 3 + 4 * a₁ ^ 3 = 0 := by linarith
    have hb3_even : (2 : ℤ) ∣ b ^ 3 := ⟨-(c ^ 3 + 2 * a₁ ^ 3), by linarith⟩
    obtain ⟨b₁, rfl⟩ := Int.prime_two.dvd_of_dvd_pow hb3_even
    have hc3_eq : c ^ 3 + 2 * a₁ ^ 3 + 4 * b₁ ^ 3 = 0 := by linarith
    have hc3_even : (2 : ℤ) ∣ c ^ 3 := ⟨-(a₁ ^ 3 + 2 * b₁ ^ 3), by linarith⟩
    obtain ⟨c₁, rfl⟩ := Int.prime_two.dvd_of_dvd_pow hc3_even
    have heq₁ : a₁ ^ 3 + 2 * b₁ ^ 3 + 4 * c₁ ^ 3 = 0 := by linarith
    have habs : (2 * a₁).natAbs + (2 * b₁).natAbs + (2 * c₁).natAbs =
        2 * (a₁.natAbs + b₁.natAbs + c₁.natAbs) := by
      simp [Int.natAbs_mul]
      omega
    have hpos : 0 < a₁.natAbs + b₁.natAbs + c₁.natAbs := by
      by_contra hnp
      have hz : a₁.natAbs + b₁.natAbs + c₁.natAbs = 0 := by omega
      have ha10 : a₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hb10 : b₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hc10 : c₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact h0 ⟨by simp [ha10], by simp [hb10], by simp [hc10]⟩
    have hlt : a₁.natAbs + b₁.natAbs + c₁.natAbs < n := by omega
    obtain ⟨ha1, hb1, hc1⟩ := ih _ hlt a₁ b₁ c₁ le_rfl heq₁
    exact ⟨by simp [ha1], by simp [hb1], by simp [hc1]⟩

lemma diagCubic_no_rat_zeros (u : Fin 3 → ℚ) (hu : cValue diagCubic u = 0) :
    u = 0 := by
  let D : ℕ := (u 0).den * (u 1).den * (u 2).den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (u 0).pos (u 1).pos) (u 2).pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let a : ℤ := (u 0).num * ((u 1).den : ℤ) * ((u 2).den : ℤ)
  let b : ℤ := (u 1).num * ((u 0).den : ℤ) * ((u 2).den : ℤ)
  let c : ℤ := (u 2).num * ((u 0).den : ℤ) * ((u 1).den : ℤ)
  have haQ : (a : ℚ) = (D : ℚ) * u 0 := by
    dsimp [a, D]; push_cast
    calc ((u 0).num : ℚ) * ((u 1).den : ℚ) * ((u 2).den : ℚ)
        = (u 0 * ((u 0).den : ℚ)) * ((u 1).den : ℚ) * ((u 2).den : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = ((u 0).den : ℚ) * ((u 1).den : ℚ) * ((u 2).den : ℚ) * u 0 := by ring
  have hbQ : (b : ℚ) = (D : ℚ) * u 1 := by
    dsimp [b, D]; push_cast
    calc ((u 1).num : ℚ) * ((u 0).den : ℚ) * ((u 2).den : ℚ)
        = (u 1 * ((u 1).den : ℚ)) * ((u 0).den : ℚ) * ((u 2).den : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = ((u 0).den : ℚ) * ((u 1).den : ℚ) * ((u 2).den : ℚ) * u 1 := by ring
  have hcQ : (c : ℚ) = (D : ℚ) * u 2 := by
    dsimp [c, D]; push_cast
    calc ((u 2).num : ℚ) * ((u 0).den : ℚ) * ((u 1).den : ℚ)
        = (u 2 * ((u 2).den : ℚ)) * ((u 0).den : ℚ) * ((u 1).den : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = ((u 0).den : ℚ) * ((u 1).den : ℚ) * ((u 2).den : ℚ) * u 2 := by ring
  have hu_eval : u 0 ^ 3 + 2 * u 1 ^ 3 + 4 * u 2 ^ 3 = 0 := by
    simpa [cValue, diagCubic] using hu
  have hintQ : ((a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [haQ, hbQ, hcQ]
    calc ((D : ℚ) * u 0) ^ 3 + 2 * ((D : ℚ) * u 1) ^ 3 + 4 * ((D : ℚ) * u 2) ^ 3
        = (D : ℚ) ^ 3 * (u 0 ^ 3 + 2 * u 1 ^ 3 + 4 * u 2 ^ 3) := by ring
      _ = 0 := by rw [hu_eval, mul_zero]
  have hint : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 := by exact_mod_cast hintQ
  obtain ⟨ha0, hb0, hc0⟩ := diagCubic_int_descent _ a b c le_rfl hint
  ext i
  fin_cases i
  · have : (D : ℚ) * u 0 = 0 := by rw [← haQ, ha0, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  · have : (D : ℚ) * u 1 = 0 := by rw [← hbQ, hb0, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  · have : (D : ℚ) * u 2 = 0 := by rw [← hcQ, hc0, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_left hD_ne

lemma diagCubic_not_isFlexLine (a : Fin 3 → ℤ) : ¬ IsFlexLine diagCubic a := by
  rintro ⟨ha_ne, c, l, hl⟩
  let aQ : Fin 3 → ℚ := fun i => (a i : ℚ)
  let cr : Fin 3 → ℚ := ![aQ 1 * l 2 - aQ 2 * l 1, aQ 2 * l 0 - aQ 0 * l 2,
    aQ 0 * l 1 - aQ 1 * l 0]
  by_cases hcr : cr ≠ 0
  · have ha_cr : ∑ i : Fin 3, (a i : ℚ) * cr i = 0 := by
      rw [Fin.sum_univ_three]; dsimp [cr, aQ]; ring
    have hl_cr : ∑ i : Fin 3, l i * cr i = 0 := by
      rw [Fin.sum_univ_three]; dsimp [cr, aQ]; ring
    have hval := hl cr ha_cr
    rw [hl_cr, zero_pow (by decide), mul_zero] at hval
    exact hcr (diagCubic_no_rat_zeros cr hval)
  · push Not at hcr
    have h0 : cr 0 = 0 := congrFun hcr 0
    have h1 : cr 1 = 0 := congrFun hcr 1
    have h2 : cr 2 = 0 := congrFun hcr 2
    dsimp [cr] at h0 h1 h2
    have hprop (i j : Fin 3) : aQ i * l j = aQ j * l i := by
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => linarith
      | 0, 2 => linarith
      | 1, 0 => linarith
      | 1, 1 => rfl
      | 1, 2 => linarith
      | 2, 0 => linarith
      | 2, 1 => linarith
      | 2, 2 => rfl
    have hex_w : ∃ (i₀ : Fin 3) (w : Fin 3 → ℚ), aQ i₀ ≠ 0 ∧ w ≠ 0 ∧
        ∑ j : Fin 3, aQ j * w j = 0 := by
      by_cases h0 : a 0 ≠ 0
      · have ha0Q : aQ 0 ≠ 0 := Int.cast_ne_zero.mpr h0
        refine ⟨0, ![-aQ 1, aQ 0, 0], ha0Q, ?_, ?_⟩
        · intro hw; exact ha0Q (congrFun hw 1)
        · rw [Fin.sum_univ_three]; dsimp; ring
      · push Not at h0
        by_cases h1 : a 1 ≠ 0
        · have ha1Q : aQ 1 ≠ 0 := Int.cast_ne_zero.mpr h1
          refine ⟨1, ![1, 0, 0], ha1Q, ?_, ?_⟩
          · intro hw; exact one_ne_zero (congrFun hw 0)
          · rw [Fin.sum_univ_three]; dsimp [aQ]; rw [h0]; norm_num
        · push Not at h1
          have h2 : a 2 ≠ 0 := by
            intro h2
            apply ha_ne
            ext i; fin_cases i <;> assumption
          have ha2Q : aQ 2 ≠ 0 := Int.cast_ne_zero.mpr h2
          refine ⟨2, ![1, 0, 0], ha2Q, ?_, ?_⟩
          · intro hw; exact one_ne_zero (congrFun hw 0)
          · rw [Fin.sum_univ_three]; dsimp [aQ]; rw [h0]; norm_num
    obtain ⟨i₀, w, hai₀, hw_ne, haw⟩ := hex_w
    have hlw : ∑ j : Fin 3, l j * w j = 0 := by
      apply mul_left_cancel₀ hai₀
      rw [mul_zero, mul_sum]
      calc ∑ j : Fin 3, aQ i₀ * (l j * w j)
          = ∑ j : Fin 3, (aQ i₀ * l j) * w j :=
              sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
        _ = ∑ j : Fin 3, (aQ j * l i₀) * w j :=
              sum_congr rfl fun j _ => by rw [hprop i₀ j]
        _ = l i₀ * ∑ j : Fin 3, aQ j * w j := by
              rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [haw, mul_zero]
    have hval := hl w haw
    rw [hlw, zero_pow (by decide), mul_zero] at hval
    exact hw_ne (diagCubic_no_rat_zeros w hval)

lemma diagCubic_offFlexLines (x : PointP2) : OffFlexLines diagCubic x :=
  fun a ha => (diagCubic_not_isFlexLine a ha).elim

/-- First explicit primitive Campana witness `[1 : 2 : 3]` (`1³ + 2·2³ + 4·3³ = 125 = 5³`). -/
def diagWitness₁ : PointP2 := ![1, 2, 3]

/-- Second explicit primitive Campana witness `[-1 : -4 : 1]`
(`(-1)³ + 2·(-4)³ + 4·1³ = -125 = (-5)³`). -/
def diagWitness₂ : PointP2 := ![-1, -4, 1]

private lemma isMFull_125 {m : ℕ} (hm : m ≤ 3) : IsMFull m 125 := by
  intro p hp hdvd
  have hdvd5 : p ∣ 5 := by
    have hnat : p ∣ (5 : ℕ) ^ 3 := by
      have : (p : ℤ) ∣ (5 : ℤ) ^ 3 := by simpa using hdvd
      exact_mod_cast Int.natCast_dvd.mp this
    exact hp.dvd_of_dvd_pow hnat
  have hp5 : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd5 |>.resolve_left hp.ne_one
  subst hp5
  have hpow : ((5 : ℤ) ^ m) ∣ (5 : ℤ) ^ 3 := pow_dvd_pow (5 : ℤ) hm
  simpa using hpow

private lemma isMFull_neg125 {m : ℕ} (hm : m ≤ 3) : IsMFull m (-125) := by
  intro p hp hdvd
  exact dvd_neg.mpr (isMFull_125 hm p hp (dvd_neg.mp hdvd))

/-- Concrete satisfiability and non-vacuity witness for the hypotheses of
`plane_cubic_campana_upper` at both `m = 2` and `m = 3`: `diagCubic` is homogeneous of
degree `3` and smooth over `ℚ̄`, and `{[1 : 2 : 3], [-1 : -4 : 1]}` is a `2`-element
projectively separated set of primitive points of height `≤ 4` off all flex lines whose
`diagCubic` values (`± 125 = ± 5³`) are simultaneously `2`-full and `3`-full. -/
theorem diagCubic_campana_nonvacuous :
    diagCubic.IsHomogeneous 3 ∧
      SmoothCubic diagCubic ∧
      ∃ s : Finset PointP2,
        #s = 2 ∧
        ProjectiveSeparatedP2 s ∧
        ∀ x ∈ s,
          IsPrimitiveP2 x ∧
          SmallP2 4 x ∧
          IsMFull 2 (eval x diagCubic) ∧
          IsMFull 3 (eval x diagCubic) ∧
          OffFlexLines diagCubic x := by
  refine ⟨diagCubic_homogeneous, diagCubic_smooth, {diagWitness₁, diagWitness₂}, ?_, ?_, ?_⟩
  · have hne : diagWitness₁ ≠ diagWitness₂ := by
      intro h; have := congrFun h 0; norm_num [diagWitness₁, diagWitness₂] at this
    simp [hne]
  · intro x hx y hy ⟨c, hc0, hscale⟩
    rcases mem_insert.mp hx with rfl | hx2 <;> rcases mem_insert.mp hy with rfl | hy2
    · rfl
    · rw [mem_singleton] at hy2; subst hy2
      have h0 := hscale 0; have h1 := hscale 1
      simp [diagWitness₁, diagWitness₂] at h0 h1
      linarith
    · rw [mem_singleton] at hx2; subst hx2
      have h0 := hscale 0; have h1 := hscale 1
      simp [diagWitness₁, diagWitness₂] at h0 h1
      linarith
    · rw [mem_singleton] at hx2 hy2; rw [hx2, hy2]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx2
    · have hev : eval diagWitness₁ diagCubic = 125 := by
        simp [diagCubic, diagWitness₁]
      have hprim₁ : IsPrimitiveP2 diagWitness₁ := by
        unfold IsPrimitiveP2
        rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
        simp [diagWitness₁]
      have hsm₁ : SmallP2 4 diagWitness₁ := fun i => by
        fin_cases i <;> simp [diagWitness₁]
      refine ⟨hprim₁, hsm₁, ?_, ?_, diagCubic_offFlexLines _⟩
      · rw [hev]; exact isMFull_125 (by decide)
      · rw [hev]; exact isMFull_125 le_rfl
    · rw [mem_singleton] at hx2; subst hx2
      have hev : eval diagWitness₂ diagCubic = -125 := by
        simp [diagCubic, diagWitness₂]
      have hprim₂ : IsPrimitiveP2 diagWitness₂ := by
        unfold IsPrimitiveP2
        rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
        simp [diagWitness₂]
      have hsm₂ : SmallP2 4 diagWitness₂ := fun i => by
        fin_cases i <;> simp [diagWitness₂]
      refine ⟨hprim₂, hsm₂, ?_, ?_, diagCubic_offFlexLines _⟩
      · rw [hev]; exact isMFull_neg125 (by decide)
      · rw [hev]; exact isMFull_neg125 le_rfl

end TruthMines.PlaneCubicCampana

end
