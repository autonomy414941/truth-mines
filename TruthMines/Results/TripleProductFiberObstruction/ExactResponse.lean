/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.CyclicPacket

/-!
# A single exact Euler ratio on the cyclic packet

Use the ratio itself. The reflected denominator is nonzero at every
integer n ≥ 2 by the modulus of the Frobenius eigenvalues.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory Filter

private lemma one_away : Away (fun _ => 1) := by
  refine ⟨{1},fun _ => 1,?_,?_⟩
  · simp
  · simp

private lemma denominator {k : ℕ} (ζ : Fifth) (z w : Twists) (β : Fin k → Circle)
    {n : ℕ} (hn : 2 ≤ n) :
    (euler (triple ζ z w β).dual).eval ((19 : ℂ)^n / 19) ≠ 0 := by
  intro h
  have ht : (19 : ℂ)^n / 19 ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  obtain ⟨v,hv,he⟩ := dual_root_eigenvalue _ ht h
  obtain ⟨l,i,j,hij⟩ := eigen_square hv he
  have hu := congrArg norm hij
  norm_num [norm_pow, norm_div] at hu
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 19) hn
  rcases hu with hu|hu <;> linarith

private def response (A : Artin ℂ Tame) (n : ℕ) : ℂ :=
  (euler A).eval (((19 : ℂ)^n)⁻¹) / (euler A.dual).eval ((19 : ℂ)^n / 19)

private lemma exact_response {k : ℕ} (ζ : Fifth) (z w : Twists) (β : Fin k → Circle) :
    Realizes (triple ζ z w β) (response (triple ζ z w β)) := by
  refine ⟨1,_,_,0,by decide,one_away,one_away,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine ⟨one_ne_zero,one_ne_zero,?_⟩
  simp only [response, one_mul,mul_one,zpow_zero,one_pow]
  exact div_mul_cancel₀ _ (denominator ζ z w β hn)

public lemma simultaneous (ζ : Fifth) (k : ℕ) :
    ∃ (r : Circle) (w : Twists) (β : Fin (k+1) → Circle) (f : ℕ → ℂ)
      (x : Fin (8*(k+1)) → Circle),
      Function.Injective x ∧ ∀ i, Realizes (triple ζ (inducing (x i) r) w β) f := by
  obtain ⟨r,w,β,x,hi,hE⟩ := cyclic_packet ζ (k+1) (by omega)
  refine ⟨r,w,β,response (triple ζ (inducing (x 0) r) w β),x,hi,fun i => ?_⟩
  have he : response (triple ζ (inducing (x 0) r) w β) =
      response (triple ζ (inducing (x i) r) w β) := by
    funext n
    unfold response
    rw [(hE 0 i).1, (hE 0 i).2]
  rw [he]
  exact exact_response _ _ _ _

end TruthMines.Results.TripleProductFiberObstruction
