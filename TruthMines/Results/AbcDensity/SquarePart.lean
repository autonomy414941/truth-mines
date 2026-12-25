module

public import TruthMines.Results.AbcDensity.Remainders

/-!
# Reduction to primitive diagonal conics

A triple for which the three radicals of the repetitions have product
greater than X has a decomposition with squarefree coefficients
of product at most X.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {m n d : ℕ} {u : RawTriple} {X : ℝ}

def root (n : ℕ) := Nat.findGreatest (fun d => d^2 ∣ n) n
def coeff (n : ℕ) := n / root n ^ 2
def roots (u : RawTriple) : RawTriple := (root u.1,root u.2.1,root u.2.2)
def coeffs (u : RawTriple) : RawTriple := (coeff u.1,coeff u.2.1,coeff u.2.2)

lemma root_dvd (hn : 0 < n) : root n ^ 2 ∣ n :=
  Nat.findGreatest_spec (P := fun d => d^2 ∣ n) hn (by simp)

lemma split_root (hn : 0 < n) : coeff n * root n ^ 2 = n := Nat.div_mul_cancel (root_dvd hn)

lemma root_max (hn : 0 < n) (hd : d ^ 2 ∣ n) : d ≤ root n :=
  Nat.le_findGreatest (P := fun d => d^2 ∣ n)
    (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) d) (Nat.le_of_dvd hn hd)) hd

lemma root_pos (hn : 0 < n) : 0 < root n := root_max hn (d := 1) (by simp)

lemma coeff_dvd (hn : 0 < n) : coeff n ∣ n := ⟨_,(split_root hn).symm⟩

lemma coeff_pos (hn : 0 < n) : 0 < coeff n := Nat.pos_of_dvd_of_pos (coeff_dvd hn) hn

lemma root_dvd_self (hn : 0 < n) : root n ∣ n :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (root_dvd hn)

lemma coeff_squarefree (hn : 0 < n) : Squarefree (coeff n) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have he : (p * root n)^2 ∣ n := by
    rw [mul_pow,sq p]
    exact (Nat.mul_dvd_mul_right hd _).trans (dvd_of_eq (split_root hn))
  exact (not_lt.mpr (root_max hn he)) (lt_mul_of_one_lt_left (root_pos hn) hp.one_lt)

lemma root_lower (hn : 0 < n) : ABC.radical (excess n) ≤ root n := by
  apply root_max hn
  rw [sq]
  have h : ABC.radical (excess n) ∣ excess n := by
    rw [ABC.radical_eq]
    exact UniqueFactorizationMonoid.radical_dvd_self
  exact (Nat.mul_dvd_mul_right h _).trans (modulus_dvd hn)

lemma coeffs_volume (hu : Admissible u) :
    volume (coeffs u) * volume (roots u)^2 = volume u := by
  simp only [volume,coeffs,roots,mul_pow]
  rw [show coeff u.1 * coeff u.2.1 * coeff u.2.2 * (root u.1^2 * root u.2.1^2 * root u.2.2^2) =
    coeff u.1 * root u.1 ^ 2 * (coeff u.2.1 * root u.2.1 ^ 2) *
      (coeff u.2.2 * root u.2.2 ^ 2) by ring]
  rw [split_root hu.1,split_root hu.2.1,split_root (sum_pos hu)]

lemma coeffs_cube (hu : Admissible u) (hx : (u.2.2:ℝ) ≤ X) : coeffs u ∈ cube ⌊X⌋₊ := by
  have hh := Nat.le_floor hx
  have he := hu.2.2.1
  simp only [cube,coeffs,mem_product,mem_Icc]
  exact ⟨⟨coeff_pos hu.1,(Nat.div_le_self _ _).trans (by omega)⟩,
    ⟨coeff_pos hu.2.1,(Nat.div_le_self _ _).trans (by omega)⟩,
    ⟨coeff_pos (sum_pos hu),(Nat.div_le_self _ _).trans hh⟩⟩

lemma coeffs_small (hu : Admissible u) (hx : (u.2.2:ℝ) ≤ X)
    (hw : X < (volume (radicals (repeats u)):ℝ)) :
    (volume (coeffs u):ℝ) ≤ X := by
  have hc : (0:ℝ) < u.2.2 := Nat.cast_pos.mpr (sum_pos hu)
  have he := hc.trans_le hx
  have hv : volume (radicals (repeats u)) ≤ volume (roots u) :=
    Nat.mul_le_mul (Nat.mul_le_mul (root_lower hu.1) (root_lower hu.2.1))
      (root_lower (sum_pos hu))
  have hs : X ≤ (volume (roots u):ℝ) := hw.le.trans (Nat.cast_le.mpr hv)
  apply le_of_mul_le_mul_right _ (pow_pos he 2)
  calc
    _ ≤ (volume (coeffs u):ℝ) * (volume (roots u):ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hs _) (Nat.cast_nonneg _)
    _ = area u * u.2.2 := by
      rw [← Nat.cast_pow,← Nat.cast_mul,coeffs_volume hu]
      simp only [volume,area,Nat.cast_mul]
    _ ≤ _ := by
      rw [mul_comm X]
      exact mul_le_mul (area_le hu hx) hx hc.le (by positivity)

end TruthMines.Results.AbcDensity
