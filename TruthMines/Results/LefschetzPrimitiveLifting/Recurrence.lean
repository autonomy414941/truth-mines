module

public import TruthMines.Results.LefschetzPrimitiveLifting.Strings
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# A rational inverse on weight two

The composite of double lowering and double raising has diagonal
coefficient ((i+1)(i+2))² on the i-th raising-kernel layer. Invert
these coefficients before passing to the next ideal layer. No finiteness
over the rationals is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
  {h e b x : B} {J : Ideal B} [J.IsTwoSided] {j i : ℕ}
local notation "D" => ad K B

omit [CharZero K] in
theorem square_grade {f : B} (hf : ⁅h, f⁆ = (-2 : K) • f) (hx : ⁅h, x⁆ = (2 : K) • x) :
    ⁅h, ⁅f, ⁅f, x⁆⁆⁆ = (-2 : K) • ⁅f, ⁅f, x⁆⁆ := by
  rw [bracket_weight hf (bracket_weight hf hx), add_neg_cancel, zero_add]

omit [CharZero K] in
theorem leading_once (he : ⁅h,e⁆ = (2 : K) • e) (hr : ⁅e,b⁆ - h ∈ J)
    {w : K} (hw : ⁅h,x⁆ = w • x) (hx : x ∈ J ^ j)
    (hm : (D e ^ (i+1)) x ∈ J ^ (j+1)) :
    (((i : K)+1)*(w+i)) • (D e ^ i) x - (D e ^ (i+1)) ⁅b,x⁆ ∈ J ^ (j+1) := by
  have hs : ⁅-h,x⁆ = (-w) • x := by rw [neg_lie, hw, neg_smul]
  have l := layer_formula (swap_grade' he) (swap_error hr) hx hs i
  convert sub_mem l (bracket_mem b hm) using 1
  module

def doubleStep (K : Type*) [Field K] [Algebra K B] (e b : B) : Module.End K B :=
  (ad K B e ^ 2) * (ad K B b ^ 2)

omit [CharZero K] in
theorem doubleStep_apply (e b x : B) :
    doubleStep K e b x = ⁅e,⁅e,⁅b,⁅b,x⁆⁆⁆⁆ := rfl

omit [CharZero K] in
theorem doubleStep_weight (he : ⁅h,e⁆ = (2 : K) • e) (hb : ⁅h,b⁆ = (-2 : K) • b)
    (hw : ⁅h,x⁆ = (2 : K) • x) :
    ⁅h, doubleStep K e b x⁆ = (2 : K) • doubleStep K e b x := by
  rw [doubleStep_apply, bracket_weight he (bracket_weight he (square_grade hb hw)),
    neg_add_cancel, zero_add]

omit [CharZero K] in
/-- On the filtration by kernels of raising powers, the diagonal
coefficients of the double step at weight two are positive integers. -/
theorem leading_twice (he : ⁅h,e⁆ = (2 : K) • e) (hb : ⁅h,b⁆ = (-2 : K) • b)
    (hr : ⁅e,b⁆ - h ∈ J) (hw : ⁅h,x⁆ = (2 : K) • x) (hx : x ∈ J ^ j)
    (hm : (D e ^ (i+1)) x ∈ J ^ (j+1)) :
    (D e ^ i) ((((i : K)+1)*(2+i))^2 • x - doubleStep K e b x) ∈ J ^ (j+1) := by
  have h1 := leading_once he hr hw hx hm
  have hw0 : ⁅h,⁅b,x⁆⁆ = (0 : K) • ⁅b,x⁆ := by rw [bracket_weight hb hw, add_neg_cancel]
  have hmore := step_layer (swap_grade' he) (swap_error hr) hx (swap_grade' hw) hm
  have h2 := leading_once he hr hw0 (bracket_mem b hx) hmore
  have hu : (D e ^ i) (doubleStep K e b x) = (D e ^ (i+1+1)) ⁅b,⁅b,x⁆⁆ := by
    rw [doubleStep_apply, pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply,
      ad_apply, ad_apply]
  rw [map_sub, map_smul, hu]
  convert add_mem h2 (ideal_smul (((i : K)+1)*(2+i)) h1) using 1
  rw [Nat.cast_add, Nat.cast_one]
  module

variable [Algebra ℚ B] [IsScalarTower ℚ K B] {R : Subalgebra ℚ B}

omit [CharZero K] [IsScalarTower ℚ K B] in
theorem rational_bracket (he : e ∈ R) (hx : x ∈ R) : ⁅e,x⁆ ∈ R :=
  R.sub_mem (R.mul_mem he hx) (R.mul_mem hx he)

theorem solve_layer (he : ⁅h,e⁆ = (2 : K) • e) (hb : ⁅h,b⁆ = (-2 : K) • b)
    (hr : ⁅e,b⁆ - h ∈ J) (her : e ∈ R) (hbr : b ∈ R)
    (hw : ⁅h,x⁆ = (2 : K) • x) (hxr : x ∈ R) (hx : x ∈ J ^ j)
    (hm : (D e ^ i) x ∈ J ^ (j+1)) :
    ∃ y ∈ R, ⁅h,y⁆ = (2 : K) • y ∧ x - doubleStep K e b y ∈ J ^ (j+1) := by
  induction i generalizing x with
  | zero =>
    refine ⟨0, R.zero_mem, by simp, ?_⟩
    rw [map_zero, sub_zero]
    exact hm
  | succ i ih =>
    let c : ℚ := (((i : ℚ)+1)*(2+i))^2
    let G := doubleStep K e b
    have hc : (c : K) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_gt (by unfold c; positivity))
    let u := (c : K) • x - G x
    have hu : ⁅h,u⁆ = (2 : K) • u := by
      unfold u G
      rw [lie_sub, lie_smul, hw, doubleStep_weight he hb hw, smul_sub, smul_comm]
    have hur : u ∈ R := by
      unfold u G
      rw [Rat.cast_smul_eq_qsmul, doubleStep_apply]
      exact R.sub_mem (R.smul_mem hxr c)
        (rational_bracket her (rational_bracket her (rational_bracket hbr (rational_bracket hbr hxr))))
    have huj : u ∈ J ^ j := sub_mem (ideal_smul _ hx)
      (bracket_mem e (bracket_mem e (bracket_mem b (bracket_mem b hx))))
    have hum : (D e ^ i) u ∈ J ^ (j+1) := by
      simpa only [u, c, G, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one, Rat.cast_ofNat] using leading_twice he hb hr hw hx hm
    obtain ⟨v, hv, hvw, hve⟩ := ih hu hur huj hum
    refine ⟨(c : K)⁻¹ • (x+v), ?_, ?_, ?_⟩
    · rw [← Rat.cast_inv, Rat.cast_smul_eq_qsmul]
      exact R.smul_mem (R.add_mem hxr hv) _
    · rw [lie_smul, lie_add, hw, hvw, ← smul_add, smul_comm]
    · have ha := ideal_smul (c : K)⁻¹ hve
      unfold u G at ha
      rw [smul_sub, smul_sub, inv_smul_smul₀ hc, sub_sub, ← smul_add] at ha
      rw [map_smul, map_add]
      exact ha

theorem rational_solve_square [FiniteDimensional K B] (he : ⁅h,e⁆ = (2 : K) • e)
    (hb : ⁅h,b⁆ = (-2 : K) • b) (hr : ⁅e,b⁆ - h ∈ J) (hn : IsNilpotent J)
    (her : e ∈ R) (hbr : b ∈ R) (hx : ⁅h,x⁆ = (2 : K) • x) (hxr : x ∈ R) :
    ∃ y ∈ R, ⁅h,y⁆ = (-2 : K) • y ∧ ⁅e,⁅e,y⁆⁆ = x := by
  let G := doubleStep K e b
  have go (n : ℕ) : ∃ y ∈ R, ⁅h,y⁆ = (2 : K) • y ∧ x - G y ∈ J ^ n := by
    induction n with
    | zero =>
      exact ⟨0, R.zero_mem, by simp, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ n ih =>
      obtain ⟨y, hy, hw, hye⟩ := ih
      have hw' : ⁅h,x-G y⁆ = (2 : K) • (x-G y) := by
        unfold G
        rw [lie_sub, hx, doubleStep_weight he hb hw, smul_sub]
      have hr' : x-G y ∈ R := R.sub_mem hxr
        (rational_bracket her (rational_bracket her (rational_bracket hbr (rational_bracket hbr hy))))
      obtain ⟨i, hi⟩ := end_of_string (by norm_num : (2 : K) ≠ 0) he hw'
      obtain ⟨v, hv, hvw, hve⟩ := solve_layer he hb hr her hbr hw' hr' hye
        (i := i) (by rw [hi]; exact zero_mem _)
      exact ⟨y+v, R.add_mem hy hv, by rw [lie_add, hw, hvw, smul_add],
        by rw [map_add, ← sub_sub]; exact hve⟩
  obtain ⟨n, hn⟩ := hn
  obtain ⟨y, hy, hw, hye⟩ := go n
  rw [hn] at hye
  refine ⟨⁅b,⁅b,y⁆⁆, rational_bracket hbr (rational_bracket hbr hy), square_grade hb hw, ?_⟩
  exact (sub_eq_zero.mp (show x - G y = 0 from hye)).symm

end
end TruthMines.Results.LefschetzPrimitiveLifting
