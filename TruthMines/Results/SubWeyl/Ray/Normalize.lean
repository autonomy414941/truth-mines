module

public import TruthMines.Results.SubWeyl.Ideals
public import TruthMines.Results.SubWeyl.Critical

/-!
# Passing from a unit ball to arbitrary coefficients

The inverse of zero in the normalization is harmless. A coefficient
with mean square zero is identically zero on the residue ring.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset

attribute [local instance] finiteRing

variable (q : NonzeroIdeal) (a : Coefficients q)

theorem rms_nonneg : 0 ≤ residueNorm q a := Real.sqrt_nonneg _

theorem rms_sq : residueNorm q a ^ 2 * Q q = ∑ r, ‖a r‖^2 := by
  unfold residueNorm
  rw [tsum_fintype,Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (Q_pos q).ne'

theorem rms_zero (h : residueNorm q a = 0) (r : Res q) : a r = 0 := by
  have he : ‖a r‖^2 ≤ ∑ s, ‖a s‖^2 := single_le_sum
    (f := fun s => ‖a s‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [← rms_sq,h] at he
  exact norm_eq_zero.mp (by nlinarith)

def normalized : Coeff where
  modl := q
  a r := a r / (residueNorm q a : ℂ)
  energy := by
    simp only [norm_div,div_pow,← sum_div,Complex.norm_real,Real.norm_eq_abs,sq_abs,← rms_sq]
    by_cases h : residueNorm q a = 0
    · simp [h,(Q_pos q).le]
    · rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

theorem normalized_eq (r : Res q) :
    (residueNorm q a:ℂ) * (normalized q a).a r = a r := by
  by_cases h : residueNorm q a = 0
  · rw [h,Complex.ofReal_zero,zero_mul,rms_zero q a h r]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h : (residueNorm q a:ℂ) ≠ 0)

theorem normalized_fixed (h : Invariant q a) :
    Invariant (normalized q a).modl (normalized q a).a := by
  intro v z
  exact congrArg (fun x : ℂ => x / (residueNorm q a:ℂ)) (h v z)

def value : Values := fun q a j s =>
  (residueNorm q a:ℂ) * continuation (normalized q a) unit_gt j s

theorem continuation_exact : Continues psi gen value := by
  intro q a h j hj
  refine ⟨(continuation_entire (normalized q a) unit_gt j).const_mul _,?_⟩
  intro s hs
  have he := ideal_series (normalized q a) (normalized_fixed q a h) j hj s hs
  refine (he.mul_left (residueNorm q a:ℂ)).congr_fun ?_
  intro I
  change a _ * _ = _ * ((normalized q a).a (Ideal.Quotient.mk q.val (gen I)) * _)
  rw [← mul_assoc,normalized_eq]

theorem individual (w : Word) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : NonzeroIdeal) (j : ℤ), j ≠ 0 → ∀ (t : ℝ) (a : Coefficients q),
      ‖value q a j (1/2 + t*Complex.I)‖ ≤ residueNorm q a * (D * rayBound w.pair.central ε q j t) := by
  obtain ⟨D,hD,h⟩ := critical_estimate unit_gt w hε
  refine ⟨D,hD,fun q j hj t a => ?_⟩
  rw [value,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rms_nonneg q a)]
  exact mul_le_mul_of_nonneg_left (h (normalized q a) j hj t) (rms_nonneg q a)

end TruthMines.Results.SubWeyl.Ray
