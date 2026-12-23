module

public import TruthMines.BiquadraticDicksonK3.Realization
public import TruthMines.BiquadraticDicksonK3.MixedRoots
public import TruthMines.BiquadraticDicksonK3.ScalarCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The rational example with t = 2 and u = 8

These parameters give b = 16/7 and c = -54/7. They are precisely
the two inputs to the finite character sums in the scalar test.
In the first residue characteristic no normalized mixed entry is
torsion. The statement is about roots with specified traces. Its
application to the cohomology of the curves uses the trace formula.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem rational_member :
    ∃ p : Parameters K, p.t = 2 ∧ p.u = 8 ∧ p.b = 16/7 ∧ p.c = -54/7 ∧
      Good p.b p.c ∧ BranchGeometry p.b p.c ∧ p.Covering ∧
      ∀ (a b : K) (ha : IsPrimitiveRoot a 8) (hb : IsPrimitiveRoot b 10), p.Response ha hb := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1:K)/2) (by decide : 0 < 8)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((1:K)/7) (by decide : 0 < 10)
  have an : a ≠ 0 := by intro h; norm_num [h] at ha
  have dn : d ≠ 0 := by intro h; norm_num [h] at hd
  have ea : a^16 * 8 = 2 := by rw [show 16 = 8*2 by decide, pow_mul, ha]; norm_num
  have ed : d^10 * (1-8) = 1-2 := by rw [hd]; norm_num
  let p : Parameters K := ⟨2,8,a,d,by norm_num,by norm_num,by norm_num,by norm_num,an,dn,ea,ed⟩
  refine ⟨p,rfl,rfl,?_,?_,?_,branch_geometry p.b_ne _,p.covering,fun _ _ => p.response⟩
  · norm_num [p, Parameters.b, ha]
  · norm_num [p, Parameters.c]
  · rw [p.good_parameters p.b_ne]
    norm_num [p]

/-- The two traces in this predicate are the trace of a pair, and
the trace of its weight-p reciprocals. -/
def TracePair {L : Type*} [Field L] (p g t : ℕ) (z r s : L) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ charSum p g t z = r+s ∧ charSum p g t z⁻¹ = p/r + p/s

theorem TracePair.realized {p g t : ℕ} {z : K} (hp : (p:K) ≠ 0)
    (h : charSum p g t z * charSum p g t z⁻¹ ≠ 0) : ∃ r s, TracePair p g t z r s := by
  let a := charSum p g t z
  let b := charSum p g t z⁻¹
  have ha : a ≠ 0 := left_ne_zero_of_mul h
  have hb : b ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨r,s,he,hd⟩ := prescribed_sum_product a (p*a/b)
  have hrs : r*s ≠ 0 := hd.trans_ne (div_ne_zero (mul_ne_zero hp ha) hb)
  refine ⟨r,s,left_ne_zero_of_mul hrs,right_ne_zero_of_mul hrs,he.symm,?_⟩
  have hr := left_ne_zero_of_mul hrs
  have hs := right_ne_zero_of_mul hrs
  change b = _
  rw [show (p:K)/r+p/s = p*(r+s)/(r*s) by field_simp; ring, he, hd]
  field_simp

theorem non_torsion :
    ∃ z : LocalClosure, IsPrimitiveRoot z 40 ∧
      (∃ r s, TracePair 41 6 2 z r s) ∧ (∃ u v, TracePair 41 6 8 z u v) ∧
      ∀ r s u v : LocalClosure, TracePair 41 6 2 z r s → TracePair 41 6 8 z u v →
      ∀ n : ℕ, 0 < n → (r/u)^n ≠ 1 := by
  obtain ⟨z,hz,h,-,h'⟩ := rank_and_scalar.{0}
  refine ⟨z,hz,TracePair.realized (by norm_num) (trace_nonzero hz (by norm_num [first41]) h.first),
    TracePair.realized (by norm_num) (trace_nonzero hz (by norm_num [second41]) h.second),?_⟩
  rintro r s u v ⟨hr,hs,e₁,e₂⟩ ⟨hu,hv,e₃,e₄⟩ n hn he
  have hw := mixed_roots (n := n) hz h (by norm_num)
    (by norm_num [first41]) (by norm_num [second41]) hr hs hu hv e₁ e₂ e₃ e₄
  rw [mul_comm 80, pow_mul, he, one_pow] at hw
  exact (h' (40*n) (Nat.mul_pos (by decide) hn)).1 hw

end Sample


end TruthMines.BiquadraticDicksonK3
