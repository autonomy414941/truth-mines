module

public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lefschetz strings in a filtered algebra

The error of the third sl₂ relation raises the ideal filtration. Work
one layer at a time, keeping the products in the original algebra.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap LieAlgebra

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "D" => ad K B

variable {h e f x : B}

omit [CharZero K] in
theorem bracket_weight {c d : K}
    (he : ⁅h, e⁆ = c • e) (hx : ⁅h, x⁆ = d • x) :
    ⁅h, ⁅e, x⁆⁆ = (d + c) • ⁅e, x⁆ := by
  rw [leibniz_lie, he, hx, smul_lie, lie_smul, add_smul, add_comm]

omit [CharZero K] in
theorem string_weight {c d : K}
    (he : ⁅h, e⁆ = c • e) (hx : ⁅h, x⁆ = d • x) (i : ℕ) :
    ⁅h, (D e ^ i) x⁆ = (d + i * c) • (D e ^ i) x := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply, bracket_weight he ih]
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem end_of_string [FiniteDimensional K B] {c d : K} (hc : c ≠ 0)
    (he : ⁅h, e⁆ = c • e) (hx : ⁅h, x⁆ = d • x) :
    ∃ i : ℕ, (D e ^ i) x = 0 := by
  by_contra! hn
  let a : ℕ → K := fun i => d + i * c
  have hinj : Function.Injective a := by
    intro i j hij
    exact Nat.cast_injective (mul_right_cancel₀ hc (add_left_cancel hij))
  apply Set.infinite_range_of_injective hinj
  refine (D h).finite_hasEigenvalue.subset ?_
  rintro _ ⟨i, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (string_weight he hx i), hn i⟩)

omit [CharZero K] in
theorem bracket_mem {J : Ideal B} [J.IsTwoSided] (e : B) (hx : x ∈ J) :
    ⁅e, x⁆ ∈ J := by
  rw [Ring.lie_def]
  exact J.sub_mem (J.mul_mem_left _ hx) (J.mul_mem_right _ hx)

omit [CharZero K] in
theorem string_mem {J : Ideal B} [J.IsTwoSided] (e : B) (hx : x ∈ J) (i : ℕ) :
    (D e ^ i) x ∈ J := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact bracket_mem _ ih

omit [CharZero K] in
theorem ideal_smul {J : Ideal B} (c : K) (hx : x ∈ J) : c • x ∈ J := by
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ hx

variable {J : Ideal B} [J.IsTwoSided] {j : ℕ}

omit [CharZero K] in
theorem layer_commutator (hr : ⁅e, f⁆ - h ∈ J) (hx : x ∈ J ^ j) {a : K}
    (hw : ⁅h, x⁆ = a • x) :
    ⁅e, ⁅f, x⁆⁆ - ⁅f, ⁅e, x⁆⁆ - a • x ∈ J ^ (j+1) := by
  rw [← hw, ← lie_lie, ← sub_lie, Ring.lie_def (⁅e, f⁆ - h)]
  apply sub_mem
  · rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hr hx
  · rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul hx hr

omit [CharZero K] in
/-- The commutator recurrence holds one step deeper in the filtration, even
when the lowering operator is only a solution in the quotient. -/
theorem layer_formula (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    (hx : x ∈ J ^ j) {w : K} (hw : ⁅h, x⁆ = w • x) (i : ℕ) :
    ⁅e, (D f ^ (i+1)) x⁆ - (D f ^ (i+1)) ⁅e, x⁆ -
        (((i : K)+1)*(w-i)) • (D f ^ i) x ∈ J ^ (j+1) := by
  induction i with
  | zero => simpa using layer_commutator hr hx hw
  | succ i ih =>
    have hc := layer_commutator hr (string_mem (K := K) f hx (i+1)) (string_weight hf hw _)
    have hi := bracket_mem f ih
    rw [pow_succ' _ (i+1), Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply,
      Nat.cast_succ]
    rw [lie_sub, lie_sub, lie_smul] at hi
    rw [show ⁅f, (D f ^ (i+1)) ⁅e, x⁆⁆ = (D f ^ (i+1+1)) ⁅e, x⁆ by
      rw [pow_succ' _ (i+1), Module.End.mul_apply, ad_apply],
      show ⁅f, (D f ^ i) x⁆ = (D f ^ (i+1)) x by
        rw [pow_succ' _ i, Module.End.mul_apply, ad_apply]] at hi
    rw [pow_succ' _ (i+1), Module.End.mul_apply, ad_apply] at hi
    convert add_mem hc hi using 1
    module

theorem highest_layer (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    (hx : x ∈ J ^ j) {w k : ℕ} (hw : ⁅h, x⁆ = (w : K) • x) (hk : k ≤ w)
    (hex : ⁅e, x⁆ ∈ J ^ (j+1)) (hfx : (D f ^ k) x ∈ J ^ (j+1)) :
    x ∈ J ^ (j+1) := by
  induction k with
  | zero => exact hfx
  | succ k ih =>
    apply ih (by omega)
    have d := layer_formula hf hr hx hw k
    have m := sub_mem (bracket_mem e hfx) (string_mem (K := K) f hex (k+1))
    have l := sub_mem m d
    rw [sub_sub_cancel] at l
    have hc : ((k : K)+1)*((w : K)-k) ≠ 0 := by
      apply mul_ne_zero
      · simpa using (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero k)
      · exact sub_ne_zero.mpr fun eq => (Nat.ne_of_gt hk) (Nat.cast_injective eq)
    simpa only [inv_smul_smul₀ hc] using ideal_smul (((k : K)+1)*((w : K)-k))⁻¹ l

omit [CharZero K] in
theorem step_layer (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    (hx : x ∈ J ^ j) {w : K} (hw : ⁅h, x⁆ = w • x) {k : ℕ}
    (hfx : (D f ^ k) x ∈ J ^ (j+1)) :
    (D f ^ (k+1)) ⁅e, x⁆ ∈ J ^ (j+1) := by
  have d := layer_formula hf hr hx hw k
  have m := bracket_mem e (bracket_mem f hfx)
  have s := ideal_smul (((k : K)+1)*(w-k)) hfx
  rw [← ad_apply K B f, ← Module.End.mul_apply, ← pow_succ'] at m
  have t := sub_mem m (add_mem d s)
  rwa [sub_add_cancel, sub_sub_cancel] at t

theorem injective_layer (he : ⁅h, e⁆ = (2 : K) • e)
    (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    (hx : x ∈ J ^ j) {w k m : ℕ} (hw : ⁅h, x⁆ = (w : K) • x) (hk : k ≤ w)
    (hex : (D e ^ m) x = 0) (hfx : (D f ^ k) x ∈ J ^ (j+1)) :
    x ∈ J ^ (j+1) := by
  induction m generalizing k w x with
  | zero =>
    have : x = 0 := hex
    exact this.symm ▸ zero_mem _
  | succ m ih =>
    have hw' : ⁅h, ⁅e, x⁆⁆ = ((↑(w+2 : ℕ) : K)) • ⁅e, x⁆ := by
      rw [bracket_weight he hw, Nat.cast_add, Nat.cast_ofNat]
    rw [pow_succ, Module.End.mul_apply, ad_apply] at hex
    exact highest_layer hf hr hx hw hk
      (ih (bracket_mem e hx) hw' (k := k+1) (by omega) hex
        (step_layer hf hr hx hw hfx)) hfx

variable [FiniteDimensional K B]

/-- On the positive weights the opposite power reflects every stage of
the ideal filtration. No complete reducibility hypothesis is used. -/
theorem reflect_power (he : ⁅h, e⁆ = (2 : K) • e)
    (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    {w k : ℕ} (hw : ⁅h, x⁆ = (w : K) • x) (hk : k ≤ w)
    (hfx : (D f ^ k) x ∈ J ^ j) : x ∈ J ^ j := by
  induction j with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ j ih =>
    obtain ⟨m, hm⟩ := end_of_string (by norm_num : (2 : K) ≠ 0) he hw
    exact injective_layer he hf hr (ih <| Ideal.pow_le_pow_right (Nat.le_succ j) hfx)
      hw hk hm hfx

theorem injective_power (he : ⁅h, e⁆ = (2 : K) • e)
    (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J) (hn : IsNilpotent J)
    {w k : ℕ} (hw : ⁅h, x⁆ = (w : K) • x) (hk : k ≤ w)
    (hfx : (D f ^ k) x = 0) : x = 0 := by
  obtain ⟨j, hj⟩ := hn
  have hx := reflect_power he hf hr hw hk (j := j) (by rw [hfx]; exact zero_mem _)
  rw [hj] at hx
  exact hx

omit [CharZero K] [FiniteDimensional K B] [J.IsTwoSided] in
theorem swap_error (hr : ⁅e, f⁆ - h ∈ J) : ⁅f, e⁆ - -h ∈ J := by
  rw [← lie_skew, neg_sub_neg, ← neg_sub]
  exact neg_mem hr

omit [CharZero K] [FiniteDimensional K B] in
theorem swap_grade (hf : ⁅h, f⁆ = (-2 : K) • f) : ⁅-h, f⁆ = (2 : K) • f := by
  rw [neg_lie, hf, neg_smul, neg_neg]

omit [CharZero K] [FiniteDimensional K B] in
theorem swap_grade' (he : ⁅h, e⁆ = (2 : K) • e) : ⁅-h, e⁆ = (-2 : K) • e := by
  rw [neg_lie, he, neg_smul]

/-- A numerical equality in a negative weight can be cancelled in the
trace quotient before passing to the full algebra. -/
theorem reflect_square (he : ⁅h, e⁆ = (2 : K) • e)
    (hf : ⁅h, f⁆ = (-2 : K) • f) (hr : ⁅e, f⁆ - h ∈ J)
    (hw : ⁅h, x⁆ = (-2 : K) • x) (hfx : ⁅e, ⁅e, x⁆⁆ ∈ J) : x ∈ J := by
  have hw' : ⁅-h, x⁆ = ((2 : ℕ) : K) • x := by simpa using swap_grade hw
  have hp : (D e ^ 2) x ∈ J ^ 1 := by
    rw [Submodule.pow_one, pow_two, Module.End.mul_apply, ad_apply, ad_apply]
    exact hfx
  simpa only [Submodule.pow_one] using
    reflect_power (swap_grade hf) (swap_grade' he) (swap_error hr) hw' le_rfl hp

end
end TruthMines.Results.LefschetzPrimitiveLifting
