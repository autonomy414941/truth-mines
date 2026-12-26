module

public import TruthMines.Results.TwistDisks.Divisors
public import TruthMines.Results.TwistDisks.Levels
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Primitive orthogonality with the diagonal removed -/

open ArithmeticFunction DirichletCharacter

def prim (u : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => ∑ x ∈ level q, x.χ u, by simp [level]⟩

theorem prim_equation (u q : ℕ) :
    (prim u * sift u (zeta : ArithmeticFunction ℂ)) q =
      if (u : ZMod q) = 1 then (q.totient : ℂ) else 0 := by
  rcases eq_or_ne q 0 with rfl|hq
  · simp
  have : NeZero q := ⟨hq⟩
  rw [mul_apply,← sum_characters_eq ℂ (u : ZMod q),← sum_chars (q := q) u]
  apply sum_congr rfl
  intro p hp
  have hd : p.2 ≠ 0 := fun h => (Nat.mem_divisorsAntidiagonal.mp hp).2
    (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,h,mul_zero])
  by_cases h : u.Coprime p.2 <;> simp [sift_apply,prim,h,zeta_apply,hd]

theorem level_card_sum (q : ℕ) :
    ∑ d ∈ q.divisors, (level d).card = q.totient := by
  have he : sift 1 (zeta : ArithmeticFunction ℂ) = zeta := by ext; simp [sift_apply]
  have hs := prim_equation 1 q
  rw [he,coe_mul_zeta_apply] at hs
  simp [prim] at hs
  exact_mod_cast hs

def off (S : Finset Twist) (u : ℕ) :=
  if u = 1 then (0 : ℂ) else ∑ x ∈ S, x.χ u

theorem off_formula (Q : ℝ) (u : ℕ) :
    off (family Q) u =
      ∑ r ∈ Icc 1 ⌊Q⌋₊, (moebius r : ℂ) *
        if u.Coprime r then ∑ d ∈ Icc 1 (⌊Q⌋₊/r), (d.totient:ℂ) * hit d u else 0 := by
  by_cases hu : u = 1
  · simp [hu,off,hit]
  let M := sift u (moebius : ArithmeticFunction ℂ)
  let P := prim u * sift u (zeta : ArithmeticFunction ℂ)
  have he : M * P = prim u := by
    unfold M P
    rw [mul_left_comm,sift_inv,mul_one]
  rw [off,ite_eq_right hu,sum_family]
  change (∑ q ∈ Icc 1 ⌊Q⌋₊, prim u q) = _
  rw [← he]
  simp_rw [mul_apply]
  rw [sum_pairs _ (fun r d => M r * P d)]
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_sum]
  by_cases h : u.Coprime r
  · rw [ite_eq_left h,show M r = (moebius r : ℂ) by simp [M,sift_apply,h]]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [show P d = _ from prim_equation u d]
    simp [hit,hu]
  simp [M,sift_apply,h]

theorem phi_expand (N u : ℕ) :
    (∑ d ∈ Icc 1 N, (d.totient:ℂ) * hit d u) =
      ∑ e ∈ Icc 1 N, (moebius e : ℂ) * ∑ d ∈ Icc 1 (N/e), (d:ℂ) * hit (e*d) u := by
  simp_rw [mul_sum,← mul_assoc]
  rw [← sum_pairs N (fun e d => (moebius e : ℂ) * (d:ℂ) * hit (e*d) u)]
  refine sum_congr rfl fun q _ => ?_
  rw [phi_eq,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

end TruthMines.Results.TwistDisks
