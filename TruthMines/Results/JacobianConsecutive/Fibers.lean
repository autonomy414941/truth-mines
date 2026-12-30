module

public import TruthMines.Results.JacobianConsecutive.Box
public import TruthMines.Results.JacobianConsecutive.Differentiate


/-!
# A fixed power divisible by every fiber is zero
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

private theorem different (P : LaurentPolyY K) (c e : K) (h : c ≠ e) :
    IsCoprime (P-C c) (P-C e) := by
  refine ⟨C ((e-c)⁻¹),-C ((e-c)⁻¹),?_⟩
  have hx : C ((e-c)⁻¹)*(C e-C c) = (1:LaurentPolyY K) := by
    rw [← (show C (e-c) = C e-C c from map_sub (algebraMap K (LaurentPolyY K)) e c),
      ← C_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),C_one]
  linear_combination hx

private theorem height_nonneg (h : G ≠ 0) : 0 ≤ vWeight 0 1 G := by
  obtain ⟨p,_,he⟩ := exists_mem_support_weight_eq_vWeight 0 1 h
  rw [← he,weight,zero_mul,one_mul,zero_add]
  exact Int.natCast_nonneg _

variable [CharZero K]

theorem PureTop.many_fibers (h : PureTop n P) (hn : 0 < n)
    (hd : ∀ c : K, P-C c ∣ G) : G = 0 := by
  have aux : ∀ (k M : ℕ) (U : LaurentPolyY K), U ≠ 0 → vWeight 0 1 U < k →
      (∀ i : ℕ, M ≤ i → P-C (i:K) ∣ U) → False := by
    intro k
    induction k with
    | zero =>
      intro M U hu hw _
      have := height_nonneg hu
      omega
    | succ k ih =>
      intro M U hu hw hall
      obtain ⟨J,hj⟩ := hall M le_rfl
      have ht := (h.fiber hn (M:K)).tip
      have hf : P-C (M:K) ≠ 0 := by intro e;rw [Tip,e,coeff_zero] at ht;contradiction
      have hh : J ≠ 0 := by intro e;apply hu;rw [hj,e,mul_zero]
      have hx := weight_le_vWeight (ρ:=0) (σ:=1) (Finsupp.mem_support_iff.mpr ht)
      simp only [weight,zero_mul,one_mul,zero_add] at hx
      rw [hj,(vWeight_and_leadForm_mul 0 1 hf hh).1] at hw
      apply ih (M+1) J hh (by omega)
      intro i hi
      have hc : (i:K) ≠ (M:K) := by exact_mod_cast (show i ≠ M by omega)
      exact (different P _ _ hc).dvd_of_dvd_mul_left (hj ▸ hall i (by omega))
  by_contra hG
  exact aux ((vWeight 0 1 G).toNat+1) 0 G hG (by omega) (fun i _ => hd i)

theorem PureTop.dependent (h : PureTop n P) (hn : 0 < n)
    (hb : ∀ (c : K) (i : ℕ), ∃ R : LaurentPolyY K,
      P-C c ∣ F^i-R ∧ Regular R ∧ Bound 1 1 n R) :
    laurentBracket P F = 0 := by
  have hall : ∀ c : K, P-C c ∣ (laurentBracket P F)^(2*boxSize n) := by
    intro c
    obtain ⟨a,ha,hd⟩ := fiber_relation (hb c)
    simpa only [zero_add] using fiber_power (k:=0) (F:=F) (P:=P) (c:=c)
      ha (by rw [pow_zero,mul_one];exact hd)
  exact eq_zero_of_pow_eq_zero (h.many_fibers hn hall)

end
end TruthMines.JacobianConsecutive
