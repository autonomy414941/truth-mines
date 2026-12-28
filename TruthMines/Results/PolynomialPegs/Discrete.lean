module

public import TruthMines.Results.PolynomialPegs.Rates

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

/-- An integer pair of offsets for which the same weighted comparison on
two geometric sequences has opposite signs. -/
structure Discrete (p q R : ℝ) where
  a : ℕ
  b : ℕ
  i : ℝ
  j : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  pos : 0 < i
  order : i < j
  top : j < 1
  long : R < i^(a+b)
  up : i^a < p + q*i^(a+b)
  down : p + q*j^(a+b) < j^a

theorem integer_test (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (hr : R < 1) :
    Nonempty (Discrete p q R) := by
  obtain ⟨r⟩ := chooseRates hp hq hs hr
  have hk := r.small
  have make (x : ℝ) (hx : 2*r.k < x) :
      ∃ n : ℕ, 0 < n ∧ x-2*r.k ≤ n*r.k ∧ n*r.k ≤ x+2*r.k := by
    let n := ⌊x/r.k⌋₊
    have hu : (n:ℝ)*r.k ≤ x := (le_div_iff₀ hk).mp (Nat.floor_le (by
      exact div_nonneg (by linarith) hk.le))
    have hl : x < ((n:ℝ)+1)*r.k := (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
    have h : 0 < (n:ℝ) := by nlinarith
    exact ⟨n,by exact_mod_cast h,by linarith,by linarith⟩
  obtain ⟨a,ha,ha1,ha2⟩ := make r.a r.outer
  obtain ⟨b,hb,hb1,hb2⟩ := make r.b r.inner
  let i := exp (-r.l*r.k)
  let j := exp (-r.m*r.k)
  have hi : 0 < i := Real.exp_pos _
  have hj : 0 < j := Real.exp_pos _
  have hl := r.pos
  have hm := r.neg
  have he (v : ℝ) :
      (p+q*exp (-v*r.k)^(a+b)) =
        exp (-v*r.k)^a * (p*exp (v*(a*r.k)) + q*exp (v*(-(b*r.k)))) := by
    rw [pow_add,← Real.exp_nat_mul,← Real.exp_nat_mul]
    rw [show v*(-(b*r.k)) = (b:ℝ)*(-v*r.k) by ring,mul_add,mul_left_comm _ p,
      ← Real.exp_add _ (v*(a*r.k)),show (a:ℝ)*(-v*r.k)+v*(a*r.k) = 0 by ring,Real.exp_zero]
    ring
  refine ⟨⟨a,b,i,j,ha,hb,hi,?_,?_,?_,?_,?_⟩⟩
  · exact Real.exp_lt_exp.mpr (by nlinarith [r.order])
  · exact Real.exp_lt_one_iff.mpr (by nlinarith)
  · unfold i
    rw [← Real.exp_nat_mul, Nat.cast_add]
    refine r.close.trans_le (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_lt_mul_of_pos_left (show (a:ℝ)*r.k+b*r.k < 7 by linarith [r.width]) hl]
  · unfold i
    rw [he]
    apply lt_mul_of_one_lt_right (pow_pos hi _)
    refine r.up.trans_le (add_le_add ?_ ?_) <;>
      apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
      rw [Real.exp_le_exp] <;> nlinarith
  · unfold j
    rw [he]
    apply mul_lt_of_lt_one_right (pow_pos hj _)
    refine lt_of_le_of_lt (add_le_add ?_ ?_) r.down <;>
      apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
      rw [Real.exp_le_exp] <;> nlinarith

end TruthMines.PolynomialPegs
