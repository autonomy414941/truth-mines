module

public import TruthMines.ContinuedFractions.Continuants
public import TruthMines.ContinuedFractions.Splitting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Normalized continuants and cancellation on a common prefix

The first column of the normalized product is (1,c), where c is
the convergent. For words UV and UW, the product adj(UV) UW loses
both copies of U. This gives a uniform smallness estimate even if
the lengths of V and W are very different.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Matrix Core.Combinatorics.Words

variable {d : ℕ → ℤ} {b i k j p : ℕ}

def product (d : ℕ → ℤ) (i k : ℕ) := liftMat (word d i k)

def q (d : ℕ → ℤ) (i k : ℕ) := product d i k 0 0

def normalized (d : ℕ → ℤ) (i k : ℕ) := (q d i k)⁻¹ • product d i k

def center (d : ℕ → ℤ) (i k : ℕ) := normalized d i k 1 0

theorem center_eq (he : block d k i = block d k j) : center d i k = center d j k := by
  unfold center normalized q product
  rw [word_eq he]

theorem product_add (d : ℕ → ℤ) (i k l : ℕ) :
    product d i (k+l) = product d i k * product d (i+k) l := by
  rw [product, word_add, map_mul]
  rfl

theorem abs_det (d : ℕ → ℤ) (i k : ℕ) : |(product d i k).det| = 1 := by
  rw [product, liftMat_det, word_det, Int.cast_pow, abs_pow]
  simp

theorem norm_entry (d : ℕ → ℤ) (i k : ℕ) (r s : Fin 2) :
    normalized d i k r s = product d i k r s / q d i k := by
  rw [normalized, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

namespace Alphabet

variable (hd : Alphabet d b)
include hd

theorem product_nonneg (i k : ℕ) (r s : Fin 2) : 0 ≤ product d i k r s := by
  rw [product, liftMat_apply]
  exact_mod_cast hd.nonneg i k r s

theorem product_le (i k : ℕ) (r s : Fin 2) : product d i k r s ≤ q d i k := by
  unfold q product
  simp only [liftMat_apply]
  exact_mod_cast hd.entry_le i k r s

theorem q_one (i k : ℕ) : 1 ≤ q d i k := by
  rw [q, product, liftMat_apply]
  exact_mod_cast hd.one_le i k

theorem q_pos (i k : ℕ) : 0 < q d i k := zero_lt_one.trans_le (hd.q_one ..)

theorem q_mul (i k l : ℕ) : q d i k * q d (i+k) l ≤ q d i (k+l) := by
  unfold q product
  simp only [liftMat_apply]
  exact_mod_cast hd.mul_le i k l

theorem norm_one (i k : ℕ) : normalized d i k 0 0 = 1 := by
  rw [norm_entry]
  exact div_self (hd.q_pos ..).ne'

theorem norm_nonneg (i k : ℕ) (r s : Fin 2) : 0 ≤ normalized d i k r s := by
  rw [norm_entry]
  exact div_nonneg (hd.product_nonneg ..) (hd.q_pos ..).le

theorem norm_abs (i k : ℕ) (r s : Fin 2) : |normalized d i k r s| ≤ 1 := by
  rw [abs_of_nonneg (hd.norm_nonneg ..), norm_entry, div_le_one (hd.q_pos ..)]
  exact hd.product_le ..

theorem center_abs (i k : ℕ) : |center d i k| ≤ 1 := hd.norm_abs ..

theorem inv_q_tail (i k l : ℕ) :
    q d (i+k) l / q d i (k+l) ≤ (q d i k)⁻¹ := by
  rw [div_le_iff₀ (hd.q_pos ..), ← div_eq_inv_mul, le_div_iff₀ (hd.q_pos ..), mul_comm]
  exact hd.q_mul ..

theorem adj_bound (i j k l : ℕ) (r s : Fin 2) :
    |((product d i k).adjugate * product d j l) r s| ≤
      2 * q d i k * q d j l := by
  have ha (u : Fin 2) : |(product d i k).adjugate r u| ≤ q d i k := by
    rw [adjugate_fin_two]
    fin_cases r <;> fin_cases u <;>
      simp [abs_of_nonneg (hd.product_nonneg ..)] <;> exact hd.product_le ..
  have hb (u : Fin 2) : |product d j l u s| ≤ q d j l := by
    rw [abs_of_nonneg (hd.product_nonneg ..)]
    exact hd.product_le ..
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul, add_mul]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (ha _) (hb _) (abs_nonneg _) (hd.q_pos ..).le)
    (mul_le_mul (ha _) (hb _) (abs_nonneg _) (hd.q_pos ..).le)

theorem adj_common (i p k l : ℕ) (r s : Fin 2) :
    |((product d i (p+k)).adjugate * product d i (p+l)) r s| ≤
      2 * q d (i+p) k * q d (i+p) l := by
  rw [product_add, product_add d i p l, adjugate_mul_distrib, mul_assoc, ← mul_assoc
    (product d i p).adjugate, adjugate_mul, smul_mul_assoc, one_mul, mul_smul_comm,
    Matrix.smul_apply, smul_eq_mul, abs_mul, abs_det, one_mul]
  exact hd.adj_bound ..


theorem adj_small {l : ℕ} (hk : p ≤ k) (hl : p ≤ l) {R : ℚ} (hR : q d i k ≤ R)
    (r s : Fin 2) :
    |(R⁻¹ • ((product d i k).adjugate * normalized d i l)) r s| ≤
      2 * (q d i p)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hr := (hd.q_pos ..).trans_le hR
  have h₁ := hd.q_pos i (p+l)
  have h₂ : q d (i+p) k / R ≤ (q d i p)⁻¹ :=
    (div_le_div_of_nonneg_left (hd.q_pos ..).le (hd.q_pos ..) hR).trans (hd.inv_q_tail ..)
  have h₃ : q d (i+p) l / q d i (p+l) ≤ 1 :=
    (hd.inv_q_tail ..).trans (inv_le_one_of_one_le₀ (hd.q_one ..))
  rw [normalized, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
    abs_mul, abs_inv, abs_of_pos h₁]
  calc
    _ ≤ R⁻¹ * ((q d i (p+l))⁻¹ * (2 * q d (i+p) k * q d (i+p) l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.adj_common ..)
        (inv_nonneg.mpr h₁.le)) (inv_nonneg.mpr hr.le)
    _ = 2 * (q d (i+p) k / R * (q d (i+p) l / q d i (p+l))) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ 2 * (q d i p)⁻¹ := by
      gcongr
      exact (mul_le_of_le_one_right (div_nonneg (hd.q_pos ..).le hr.le) h₃).trans h₂

theorem row_small (h : p ≤ k) (s : Fin 2) :
    |normalized d i k 1 s - center d i p * normalized d i k 0 s| ≤ 2 * (q d i p)⁻¹ := by
  have he := hd.adj_small (le_refl p) h (le_refl (q d i p)) 1 s
  rw [Matrix.smul_apply, smul_eq_mul, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at he
  rw [center, norm_entry d i p]
  have hq := (hd.q_pos i p).ne'
  convert he using 2
  change _ = (q d i p)⁻¹ * (-product d i p 1 0 * normalized d i k 0 s + q d i p * normalized d i k 1 s)
  field_simp
  ring

end Alphabet
end TruthMines.ContinuedFractions
