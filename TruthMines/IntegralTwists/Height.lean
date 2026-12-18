import TruthMines.IntegralTwists.Center

/-!
# Root heights and the integral coordinate

The coordinate n·lc(F)·x + [X^(n-1)]F is integral. It is the
centred variable with denominators cleared, including at the bad primes.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

/-- Root height, using the degree of F. -/
def ht (F : ℤ[X]) (d : ℤ) := |(d : ℝ)|^((F.natDegree : ℝ)⁻¹)

def radius (F : ℤ[X]) := (ht F F.leadingCoeff)⁻¹

def exponent (F : ℤ[X]) (k : ℕ) := (k : ℝ)/F.natDegree

def slope (F : ℤ[X]) : ℤ := (F.natDegree : ℤ)*F.leadingCoeff

def offset (F : ℤ[X]) : ℤ := F.coeff (F.natDegree-1)

def coord (F : ℤ[X]) (x : ℤ) := slope F*x + offset F

variable {F : ℤ[X]} {d : ℤ} {k y : ℕ}

lemma ht_nonneg (F : ℤ[X]) (d : ℤ) : 0 ≤ ht F d := rpow_nonneg (abs_nonneg _) _

lemma ht_one (F : ℤ[X]) (hd : d ≠ 0) : 1 ≤ ht F d := by
  apply one_le_rpow _ (by positivity)
  have he : (1 : ℤ) ≤ |d| := by have := abs_pos.mpr hd; omega
  exact_mod_cast he

lemma ht_pow (hn : 0 < F.natDegree) (d : ℤ) :
    (ht F d)^F.natDegree = |(d : ℝ)| := rpow_inv_natCast_pow (abs_nonneg _) hn.ne'

lemma ht_mul (F : ℤ[X]) (d : ℤ) (y k : ℕ) :
    ht F (d * (y : ℤ)^k) = ht F d * (y : ℝ)^(exponent F k) := by
  simp only [ht,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y),exponent,div_eq_mul_inv]
  rw [mul_rpow (abs_nonneg _) (by positivity),rpow_natCast_mul (by positivity : 0 ≤ (y : ℝ))]

lemma radius_pos (hn : 0 < F.natDegree) : 0 < radius F :=
  inv_pos.mpr (zero_lt_one.trans_le (ht_one F (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt hn))))

lemma exponent_pos (hn : 0 < F.natDegree) (hk : 0 < k) : 0 < exponent F k := by
  unfold exponent; positivity

lemma slope_ne_zero (hn : 0 < F.natDegree) : slope F ≠ 0 :=
  mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))

lemma coord_injective (hn : 0 < F.natDegree) : Function.Injective (coord F) :=
  fun _ _ he => mul_left_cancel₀ (slope_ne_zero hn) (add_right_cancel he)

theorem height_estimates (hn : 2 ≤ F.natDegree) :
    ∃ B A C : ℝ, 1 ≤ B ∧ 0 < A ∧ 0 < C ∧ ∀ x : ℤ,
      abs (|(x : ℝ)| - radius F * ht F (F.eval x)) ≤ B ∧
      abs (|(coord F x : ℝ)| - A * ht F (F.eval x)) * ht F (F.eval x) ≤ C := by
  have hn' : 0 < F.natDegree := by omega
  have hs : (slope F : ℝ) ≠ 0 := by exact_mod_cast slope_ne_zero hn'
  have hr := radius_pos hn'
  let p := F.map (Int.castRingHom ℝ)
  let b := (offset F : ℝ)/slope F
  have hd : p.natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective F
  have hl : p.leadingCoeff = ↑F.leadingCoeff :=
    leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective F
  have hc : p.coeff (p.natDegree-1) = p.natDegree*p.leadingCoeff*b := by
    rw [hd,hl,coeff_map]
    change (offset F : ℝ) = _
    rw [show (F.natDegree : ℝ) * F.leadingCoeff = (slope F : ℝ) by simp [slope]]
    exact (mul_div_cancel₀ _ hs).symm
  obtain ⟨D,hD,h⟩ := centred_estimate (by omega : 2 ≤ p.natDegree) hc
  have hd' := zero_lt_one.trans_le hD
  refine ⟨D+|b|,|(slope F : ℝ)| * radius F,|(slope F : ℝ)| * D / radius F,
    hD.trans (le_add_of_nonneg_right (abs_nonneg _)),by positivity,by positivity,?_⟩
  intro x
  let H := ht F (F.eval x)
  have hH : 0 ≤ H := ht_nonneg ..
  have he : |p.eval (x : ℝ)| = |p.leadingCoeff| * (radius F*H)^p.natDegree := by
    have hev : p.eval (x : ℝ) = ↑(F.eval x) := eval_map_apply (Int.castRingHom ℝ) x
    rw [hd,hl,hev,mul_pow,show H = ht F (F.eval x) from rfl,ht_pow hn',radius,
      inv_pow,ht_pow hn',← mul_assoc,mul_inv_cancel₀,one_mul]
    exact abs_ne_zero.mpr (by exact_mod_cast leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn'))
  obtain ⟨h₁,h₂⟩ := h x (radius F*H) (by positivity) he
  constructor
  · apply (abs_sub_le _ |(x : ℝ)+b| _).trans
    rw [add_comm D]
    apply add_le_add _ h₁
    exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (by rw [sub_add_cancel_left,abs_neg])
  · have heq : (coord F x : ℝ) = (slope F : ℝ) * ((x : ℝ)+b) := by
      rw [coord,Int.cast_add,Int.cast_mul,mul_add,mul_div_cancel₀ _ hs]
    rw [heq,abs_mul, mul_assoc (|(slope F : ℝ)|) (radius F), ← mul_sub, abs_mul,
      abs_abs, le_div_iff₀ hr]
    change |(slope F : ℝ)| * abs (|(x : ℝ)+b| - radius F*H) * H * radius F ≤ _
    rw [mul_assoc, mul_comm H, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

end IntegralTwists
