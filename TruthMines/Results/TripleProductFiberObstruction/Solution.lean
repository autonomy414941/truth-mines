/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement
import TruthMines.Results.TripleProductFiberObstruction.Invariants
import TruthMines.Results.TripleProductFiberObstruction.Corrections

/-!
# Obstruction to triple-product reciprocity

First eliminate the unknown output of the rule. This is possible because both
first-block parameters have identical character tests, including all ramified
levels. Each side is now an exponential polynomial. Delete the 19-parts of
the bases. Exceptional corrections stay put and the two Euler arguments
become 1 and 1/19. Only one of the four Euler denominators vanishes.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory Filter

private def cross (d : ℕ) (A B : Artin ℂ Tame)
    (k : ℤ) (b a' : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((19 : ℂ) ^ k) ^ n * b n * (euler A).eval (((19 : ℂ) ^ (d * n))⁻¹) *
    a' n * (euler B.dual).eval ((19 : ℂ) ^ (d * n) / 19)

private lemma remove_cross (d : ℕ) (A B : Artin ℂ Tame) (k : ℤ)
    {b a' : ℕ → ℂ} (hb : Away b) (ha' : Away a') :
    Removes (cross d A B k b a')
      (fun n => 1 * b n * (euler A).eval 1 * a' n * (euler B.dual).eval (1 / 19)) :=
  ((((Removes.conductor k).mul (Removes.away hb)).mul
    (Removes.forward d (euler A))).mul (Removes.away ha')).mul
      (Removes.reflected d (euler B.dual))

private lemma incompatible (d : ℕ) (A B : Artin ℂ Tame) (response : ℕ → ℂ)
    (hA : Realizes d A response) (hB : Realizes d B response)
    (ha0 : (euler A).eval 1 = 0) (hb0 : (euler B).eval 1 ≠ 0) : False := by
  obtain ⟨a, b, k, ha, hb, hf⟩ := hA
  obtain ⟨a', b', k', ha', hb', hf'⟩ := hB
  have he : ∀ᶠ n in atTop,
      cross d A B k b a' n = cross d B A k' b' a n := by
    filter_upwards [hf, hf'] with n hn hn'
    unfold cross
    rw [← hn.2.2, ← hn'.2.2]
    ring
  have h := (remove_cross d A B k hb ha').respects
    (remove_cross d B A k' hb' ha) he
  obtain ⟨n, hn, hn'⟩ := (hf.and hf').exists
  have hc := congrFun h n
  rw [ha0, mul_zero, zero_mul, zero_mul, one_mul] at hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn'.2.1 hb0) hn.1)
    (reflected_ne A) hc.symm

public theorem noFiberReciprocity : Claim.noFiberReciprocity := by
  rintro d _ ⟨rule, h⟩
  have h1 := h untwisted
  have hi := h quarticTwist
  rw [equal_inputs] at hi
  exact incompatible d _ _ _ h1 hi root_untwisted nonroot_twisted

end TruthMines.Results.TripleProductFiberObstruction
