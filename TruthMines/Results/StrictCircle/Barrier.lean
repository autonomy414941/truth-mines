module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Core.Combinatorics.GraphSpectrum.GraphPowers
public import TruthMines.Results.StrictCircle.Rates
public import TruthMines.Results.StrictCircle.Fractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform exponential obstruction to all comparisons of powers,
including auxiliary copies on both sides. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon TruthMines.Results.FractionalSpectrum TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.StrictCircle

variable {n a b p q : ℕ}

abbrev MapsAt (p q n a b : ℕ) :=
  ((Graph.clique a).prod ((fraction 5 2).power n)).Maps
    ((Graph.clique b).prod ((fraction p q).power n))

theorem conversion :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ p q n a b : ℕ, 2*p < 5*q → MapsAt p q n a b →
      (a : ℝ) ≤ b * ρ^n := by
  obtain ⟨ρ,hp,hρ,h⟩ := block_bound
  refine ⟨ρ,hp,hρ,?_⟩
  rintro p q n a b hpq ⟨f,hf⟩
  let tag (x : Fin a × Vec n) : Fin b := (f x).1
  let image (x : Fin a × Vec n) : (Fin n → (Fin p)) := (f x).2
  let S (i : Fin b) : Type := {x // tag x = i}
  have bound (i : Fin b) : (Fintype.card (S i) : ℝ) ≤ (5*ρ)^n := by
    refine h (S i) n {
      tag := fun x => x.val.1.val
      src := fun x => x.val.2
      exactInput := fun _ _ e g => Subtype.ext (Prod.ext (Fin.ext e) g)
      dst := fun x j => site (image x.val j)
      level := fun x j => offset (image x.val j)
      reflect := ?_ }
    intro x y he
    have nonadj : ¬((Graph.clique a).prod ((fraction 5 2).power n)).D.Adj x.val y.val := by
      intro hx
      rcases hf hx with e | ⟨j,e⟩
      · exact e (x.property.trans y.property.symm)
      · exact confusable hpq (he j) e
    have e : x.val.1 = y.val.1 := by_contra fun g => nonadj (.inl g)
    exact ⟨congrArg Fin.val e,fun j => close_input _ _ fun k => nonadj (.inr ⟨j,k⟩)⟩
  have count : (∑ i, Fintype.card (S i)) = a * 5^n := by
    simpa only [Fintype.card_sigma,Fintype.card_prod,card_word,Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
  have w := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [← Nat.cast_sum,count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  push_cast at w
  rw [mul_pow] at w
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (5:ℝ)^n)).mp
  linarith

private theorem scale {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) :
    ∃ d : ℕ, 0 < d ∧ ρ * (((d : ℝ) + 1)/d)^2 < 1 := by
  obtain ⟨s,hs,h₁,h₂⟩ := exists_pow_btwn (show 2 ≠ 0 by decide) hr zero_lt_one
  have h : s < 1 := by nlinarith
  obtain ⟨d,hd⟩ := exists_nat_gt (s/(1-s))
  have p := (div_pos hs (by linarith : 0 < 1-s)).trans hd
  refine ⟨d,Nat.cast_pos.mp p,?_⟩
  have e : s * (((d : ℝ)+1)/d) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    rw [div_lt_iff₀ (by linarith : 0 < 1-s)] at hd
    linarith
  have w := pow_le_one₀ (by positivity) e (n := 2)
  rw [mul_pow] at w
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h₁ (by positivity)) w

theorem barrier :
    ∃ d : ℕ, 0 < d ∧ ∀ p q : ℕ, 2*p < 5*q → ∀ B : ℕ, ¬∀ n : ℕ,
      ((Graph.clique ((d*d)^n)).prod ((fraction 5 2).power n)).Maps
        ((Graph.clique (B*((d+1)*(d+1))^n)).prod ((fraction p q).power n)) := by
  obtain ⟨ρ,hp,hr,h⟩ := conversion
  obtain ⟨d,hd,t⟩ := scale hp hr
  refine ⟨d,hd,fun p q hpq B f => ?_⟩
  have b := h _ _ 0 _ _ hpq (f 0)
  simp only [pow_zero,mul_one,Nat.cast_one] at b
  have hB : 0 < (B:ℝ) := zero_lt_one.trans_le b
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(B:ℝ)) t
  have g := h _ _ n _ _ hpq (f n)
  push_cast at g
  rw [lt_div_iff₀ hB] at hn
  have pd : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have e : ((d:ℝ)*d)^n * ((ρ*((d+1:ℝ)/d)^2)^n * B) =
      (B:ℝ)*((d+1)*(d+1))^n * ρ^n := by
    generalize ((d:ℝ)+1) = v
    simp only [mul_pow,div_pow]
    field_simp
    ring
  exact g.not_gt (e ▸ (mul_lt_of_lt_one_right (by positivity) hn))

end TruthMines.Results.StrictCircle
