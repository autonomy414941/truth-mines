module

public import TruthMines.Results.CliqueFreeLists.Reserve

/-!
# Initial cost on a graph of exponential order
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

variable {K : Type*} {H : V → Finset K} {R D : Finset K} {i : K} {t : ℝ}

open Real

variable {ε : ℝ}

private theorem factor_bound (h : Rates d m b s) (he : 0 < ε)
    (large : 16 ≤ ε * (1+ε*b)) {k : ℕ} (size : ε*d ≤ k) :
    (1-b/d)^k ≤ ε/16 := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.pos
  have hb : 0 < b := by linarith [h.gain]
  have nn := sub_nonneg.mpr ((div_le_one hd).mpr h.cap)
  calc
    _ ≤ exp (-(b/d))^k :=
      pow_le_pow_left₀ nn (by linarith [add_one_le_exp (-(b/d))]) _
    _ ≤ exp (-(ε*b)) := by
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      have le := mul_le_mul_of_nonneg_right size hb.le
      field_simp
      linarith
    _ ≤ ε/16 := by
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith only [large,mul_le_mul_of_nonneg_left (add_one_le_exp (ε*b)) he.le]

theorem start_exposure (h : Rates d m b s) (he : 0 < ε) (large : 16 ≤ ε * (1+ε*b))
    (bound : Bound G f S d) (hy : y ∈ S) (size : ∀ x ∈ S, ε*d ≤ (#(H x ∩ R):ℝ)) :
    exposure G f H d b s (ε*d/8) R S y ≤ exp (-(s*ε*d/16)) := by
  have le : ∑ x ∈ back G f S y, factor H d b R x ≤ ε*d/16 := by
    refine le_trans (sum_le_sum (s := back G f S y) (g := fun _ => ε/16)
      (fun x hx => factor_bound h he large (size x (mem_back.mp hx).1))) ?_
    rw [sum_const,nsmul_eq_mul]
    have bnd : (#(back G f S y):ℝ) ≤ d := by exact_mod_cast bound y hy
    linarith only [mul_le_mul_of_nonneg_left bnd he.le]
  unfold exposure
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left le h.small.le]

theorem start_reserve (h : Rates d m b s) (he : 0 < ε)
    (size : ε*d ≤ (#(H y ∩ R):ℝ)) :
    reserve H (ε*d/8) R ∅ y ≤ exp (-(s*ε*d/16)) := by
  simp only [reserve,inter_empty,card_empty,pow_zero,mul_one]
  have base : (3/4:ℝ) ≤ exp (-1/4) := by linarith [add_one_le_exp (-1/4:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) base _)
    (exp_pos _).le) ?_
  rw [← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  have pos : 0 ≤ ε*d := by positivity
  linarith only [size,pos,mul_le_mul_of_nonneg_right h.unit pos]

theorem start (h : Rates d m b s) (he : 0 < ε) (large : 16 ≤ ε * (1+ε*b))
    (bound : Bound G f S d) (size : ∀ x ∈ S, ε*d ≤ (#(H x ∩ R):ℝ))
    (few : (#S:ℝ) ≤ exp (s*ε/64*d)) (big : 1 ≤ s*ε/64*d) :
    penalty G f H d b s (ε*d/8) S R ∅ S < 1 := by
  let c := s*ε/64
  have two : 2 < exp (3*c*d) := by
    unfold c
    linarith only [big,add_one_le_exp (3*(s*ε/64)*d)]
  have le : penalty G f H d b s (ε*d/8) S R ∅ S ≤
      ∑ _y ∈ S, (exp (-(s*ε*d/16)) + exp (-(s*ε*d/16))) :=
    sum_le_sum fun y hy => add_le_add (start_exposure h he large bound hy size)
      (start_reserve h he (size y hy))
  rw [sum_const,nsmul_eq_mul] at le
  refine lt_of_le_of_lt (le.trans (mul_le_mul_of_nonneg_right few (by positivity))) ?_
  rw [mul_add,← exp_add, show s*ε/64*d + -(s*ε*d/16) = -(3*c*d) by unfold c; ring,
    exp_neg,← two_mul,← div_eq_mul_inv]
  exact (div_lt_one (exp_pos _)).mpr two

end TruthMines.Results.CliqueFreeLists
