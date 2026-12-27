module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Excitation sums from one purity measurement

A trace ratio detects the total relative weight away from a single
mode. The comparison below is sharp for two modes. Power interpolation
applies both to the whole trace and after removing the selected mode.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

/-- A moment comparison in integral powers, also valid for zero total mass. -/
theorem momentComparison {ι : Type*} {f g : ι → ℝ} {a b : ℝ} {k l : ℕ}
    (hk : 0 < k) (hkl : k ≤ l) (hf : HasSum f a) (hg : HasSum g b)
    (hfn : ∀ j, 0 ≤ f j) (hgn : ∀ j, 0 ≤ g j) (h : ∀ j, f j ^ k ≤ g j ^ l) :
    a ^ k ≤ b ^ l := by
  have hb := hg.nonneg hgn
  let c := b ^ ((↑(l-k : ℕ) : ℝ) / k)
  have hc : 0 ≤ c := Real.rpow_nonneg hb _
  have hc' : c ^ k = b ^ (l-k) := by
    unfold c
    rw [← Real.rpow_mul_natCast hb,
      div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0), Real.rpow_natCast]
  have hi (j) : f j ≤ g j * c := by
    apply (pow_le_pow_iff_left₀ (hfn j) (mul_nonneg (hgn j) hc) hk.ne').mp
    rw [mul_pow, hc']
    apply (h j).trans
    conv_lhs => rw [← Nat.add_sub_of_le hkl, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hgn j) (le_hasSum hg j fun i _ => hgn i) _) (pow_nonneg (hgn j) _)
  have hu := pow_le_pow_left₀ (hf.nonneg hfn) (hasSum_le hi hf (hg.mul_right c)) k
  rwa [mul_pow, hc', ← pow_add, Nat.add_sub_of_le hkl] at hu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)
variable {n m k l : ℕ}

theorem moment_Z (hn : 0 < n) (hm : 0 < m) (hk : 0 < k)
    (hkl : k ≤ l) (he : m*k = n*l) : T.Z m ^ k ≤ T.Z n ^ l := by
  apply momentComparison hk hkl (T.powers m hm) (T.powers n hn)
    (fun j => pow_nonneg (T.nonneg j) _) (fun j => pow_nonneg (T.nonneg j) _)
  intro j
  rw [← pow_mul, ← pow_mul, he]

/-- Weight of all modes except one, relative to its own weight. -/
def excitation (i : T.Index) (n : ℕ) : ℝ := T.Z n / T.value i ^ n - 1

variable {i : T.Index}

theorem hasSum_excitation [DecidableEq T.Index] (hi : 0 < T.value i) (hn : 0 < n) :
    HasSum (fun j => if j = i then 0 else (T.value j / T.value i)^n)
      (T.excitation i n) := by
  have h := (hasSum_ite_sub_hasSum (T.powers n hn) i).div_const (T.value i ^ n)
  rw [sub_div, div_self (pow_pos hi n).ne'] at h
  refine h.congr_fun fun j => ?_
  split <;> simp [*, div_pow]

theorem excitation_nonneg (hi : 0 < T.value i) (hn : 0 < n) :
    0 ≤ T.excitation i n := by
  classical
  refine (T.hasSum_excitation hi hn).nonneg fun j => ?_
  split
  · exact le_rfl
  exact pow_nonneg (div_nonneg (T.nonneg _) hi.le) _

theorem excitation_mode (hi : 0 < T.value i) (hn : 0 < n) {j : T.Index} (hj : j ≠ i) :
    (T.value j / T.value i) ^ n ≤ T.excitation i n := by
  classical
  have h := le_hasSum (T.hasSum_excitation hi hn) j fun a _ => by
    split
    · exact le_rfl
    exact pow_nonneg (div_nonneg (T.nonneg _) hi.le) _
  simpa only [ite_eq_right hj] using h

theorem moment_excitation (hi : 0 < T.value i) (hn : 0 < n) (hm : 0 < m)
    (hk : 0 < k) (hkl : k ≤ l) (he : m*k = n*l) :
    T.excitation i m ^ k ≤ T.excitation i n ^ l := by
  classical
  apply momentComparison hk hkl (T.hasSum_excitation hi hm) (T.hasSum_excitation hi hn)
  · intro j
    split
    · exact le_rfl
    exact pow_nonneg (div_nonneg (T.nonneg _) hi.le) _
  · intro j
    split
    · exact le_rfl
    exact pow_nonneg (div_nonneg (T.nonneg _) hi.le) _
  · intro j
    split
    · rw [zero_pow hk.ne', zero_pow (hk.trans_le hkl).ne']
    rw [← pow_mul, ← pow_mul, he]

theorem excitation_trace (i : T.Index) (n : ℕ) :
    1 + T.excitation i n = T.Z n / T.value i ^ n := by
  rw [excitation, add_sub_cancel]

theorem excitation_defect (hi : 0 < T.value i) (hn : 0 < n) :
    (1 + T.excitation i n)^2 = (1 + T.defect n) * (1 + T.excitation i (2*n)) := by
  rw [excitation_trace, excitation_trace, defect, add_sub_cancel, div_pow,
    ← pow_mul, Nat.mul_comm n 2, div_mul_div_comm]
  have hz := (T.pos (2*n) (by omega)).ne'
  have hv := (pow_pos hi (2*n)).ne'
  field_simp

/-- The excess of inverse purity for relative weights 1 and x. -/
def twoMode (x : ℝ) : ℝ := 2*x / (1+x^2)

theorem twoMode_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ twoMode x :=
  div_nonneg (by positivity) (by positivity)

theorem twoMode_lt_one {x : ℝ} (hx : x < 1) : twoMode x < 1 := by
  rw [twoMode, div_lt_iff₀ (by positivity)]
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)]

theorem twoMode_excitation_le (hi : 0 < T.value i) (hn : 0 < n) :
    twoMode (T.excitation i n) ≤ T.defect n := by
  have hh := T.moment_excitation hi hn (m := 2*n) (by omega)
    (k := 1) (l := 2) (by decide) (by decide) (by ring)
  rw [pow_one] at hh
  have h := (T.excitation_defect hi hn).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hh) (add_nonneg zero_le_one (T.defect_nonneg hn)))
  rw [twoMode, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- An upper bound in the two-mode parametrization yields a single root
mode and a bound on the entire complement. -/
theorem excitation_of_defect (hn : 0 < n) {x : ℝ} (hx' : x < 1)
    (hd : T.defect n ≤ twoMode x) :
    ∃ i, 0 < T.value i ∧ T.excitation i n ≤ x := by
  obtain ⟨i, hi, hh⟩ := T.exists_heavy_mode hn
  have hl : T.excitation i n ≤ T.defect n := by
    rw [excitation, sub_le_iff_le_add, div_le_iff₀ (pow_pos hi n)]
    unfold mass at hh
    have hz := T.pos n hn
    field_simp at hh
    linarith only [hh]
  have hy := (hl.trans hd).trans_lt (twoMode_lt_one hx')
  have h := (T.twoMode_excitation_le hi hn).trans hd
  rw [twoMode, twoMode, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hprod : T.excitation i n * x < 1 :=
    (mul_le_of_le_one_right (T.excitation_nonneg hi hn) hx'.le).trans_lt hy
  refine ⟨i, hi, ?_⟩
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hprod)
  linarith only [h]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
