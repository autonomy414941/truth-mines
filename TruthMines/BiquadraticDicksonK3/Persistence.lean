module

public import TruthMines.BiquadraticDicksonK3.Specialize
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Nonvanishing for all powers

At a suitable residue place above each counting prime, both trace
numerators are units. The second-kind recurrence reduces to a single
power there. Consequently neither eigenvalue ratio becomes torsion,
and the same square classes can be used after every base extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K : Type*} [Field K] [CharZero K] {x y : K}

theorem reduction_test {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a^2 = 2) (hb : b^2 = 5) {v : Coordinates} (hu : v.atPoint a b ≠ 0)
    (hx : x^2 = 2) (hy : y^2 = 5) {n : ℕ} (hn : 0 < n) :
    seq (v.atPoint x y) (2*(p:K)) n ≠ 0 := by
  intro h
  have hv : (v.expansion (2*p) n).atPoint x y = 0 := by
    rw [Coordinates.at_expansion hx hy]
    push_cast
    exact h
  have e := Coordinates.specialize hx hy hv a b
  rw [Coordinates.at_expansion ha hb, Nat.cast_mul, ZMod.natCast_self, mul_zero] at e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [seq_zero] at e
  exact pow_ne_zero _ hu e

theorem persist41 (hx : x^2 = 2) (hy : y^2 = 5) {n : ℕ} (hn : 0 < n) :
    seq (first41.atPoint x y) (2*41) n ≠ 0 ∧ seq (second41.atPoint x y) (2*41) n ≠ 0 := by
  let _ : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h : (24 : ZMod 41)^2 = 2 := by decide +kernel
  have j : (13 : ZMod 41)^2 = 5 := by decide +kernel
  have h₁ := reduction_test h j (v := first41) (by decide +kernel) hx hy hn
  have h₂ := reduction_test h j (v := second41) (by decide +kernel) hx hy hn
  simp only [Nat.cast_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem persist281 (hx : x^2 = 2) (hy : y^2 = 5) {n : ℕ} (hn : 0 < n) :
    seq (first281.atPoint x y) (2*281) n ≠ 0 ∧ seq (second281.atPoint x y) (2*281) n ≠ 0 := by
  let _ : Fact (Nat.Prime 281) := ⟨by norm_num⟩
  have h : (149 : ZMod 281)^2 = 2 := by decide +kernel
  have j : (75 : ZMod 281)^2 = 5 := by decide +kernel
  have h₁ := reduction_test h j (v := first281) (by decide +kernel) hx hy hn
  have h₂ := reduction_test h j (v := second281) (by decide +kernel) hx hy hn
  simp only [Nat.cast_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Sample


end TruthMines.BiquadraticDicksonK3
