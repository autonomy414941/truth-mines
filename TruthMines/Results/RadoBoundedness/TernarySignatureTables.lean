module

public import TruthMines.Results.RadoBoundedness.TernarySignatures

/-!
# Eleven colours for two 3-adic coefficient valuation patterns

Each row of the tables below lists the signatures in one colour class. A signature
is encoded as 27 times the valuation modulo 4 plus the unit part modulo 27.
After scaling, the first two coefficient units are `1` and `8` or `1` and `17`
modulo 27. Since `8 * 17 ≡ 1`, swapping the first two coefficients turns the
second case into the first. The argument of `tables` is the third normalized
coefficient unit.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.TernarySignatures

private def tables : ℕ → Table
  | 1 =>
    [[1, 5, 11, 56, 70, 71, 76],
     [28, 32, 34, 44, 47, 49, 104],
     [2, 7, 13, 14, 55, 74],
     [41, 82, 83, 86, 88, 98, 103],
     [10, 16, 52, 85, 91, 97],
     [35, 37, 43, 50, 92, 95, 100],
     [26, 62, 64, 65, 67, 68, 79],
     [4, 8, 19, 20, 23, 25, 77],
     [29, 31, 46, 53, 89, 106],
     [17, 22, 58, 59, 61, 73, 80],
     [38, 40, 94, 101, 107]]
  | 2 =>
    [[1, 13, 14, 17, 20, 25, 58],
     [2, 5, 28, 43, 68, 85],
     [16, 26, 55, 61, 62, 65, 67],
     [32, 44, 49, 52, 82, 101, 104],
     [4, 7, 10, 11, 23, 73, 77],
     [34, 37, 40, 41, 47, 53, 100],
     [22, 56, 59, 64, 76, 79, 80],
     [8, 71, 74, 88, 91],
     [19, 35, 38, 70, 89, 95],
     [29, 46, 86, 92, 94, 97, 98],
     [31, 50, 83, 103, 106, 107]]
  | 4 =>
    [[1, 17, 23, 25, 65, 73, 77],
     [28, 40, 47, 50, 92, 98, 103],
     [4, 7, 20, 26, 55, 56, 59],
     [29, 31, 44, 82, 86, 89, 97],
     [10, 11, 14, 16, 58, 61, 62],
     [13, 19, 37, 52, 67, 79],
     [8, 22, 64, 68, 70, 71, 76],
     [34, 41, 85, 88, 91, 101],
     [32, 38, 43, 46, 49, 53, 95],
     [83, 94, 100, 104, 106, 107],
     [2, 5, 35, 74, 80]]
  | 5 =>
    [[1, 13, 20, 23, 26, 77, 79],
     [28, 35, 49, 50, 52, 85, 92],
     [5, 16, 55, 56, 59, 62, 67],
     [32, 37, 43, 82, 83, 86, 94],
     [2, 10, 17, 22, 64, 80],
     [31, 38, 46, 89, 91, 97, 104],
     [19, 41, 47, 58, 70, 95, 98],
     [14, 25, 61, 65, 68, 71, 73],
     [34, 53, 88, 100, 101, 103, 107],
     [4, 7, 29, 44, 76],
     [8, 11, 40, 74, 106]]
  | 7 =>
    [[1, 13, 46, 70, 91],
     [28, 31, 32, 38, 43, 88, 104],
     [8, 16, 22, 55, 56, 58, 71],
     [52, 82, 86, 92, 94, 98, 106],
     [10, 11, 67, 77, 79, 80],
     [34, 35, 37, 40, 47, 50, 85],
     [7, 23, 59, 61, 64, 65, 76],
     [4, 17, 19, 20, 25, 73, 74],
     [44, 49, 95, 97, 100, 103, 107],
     [2, 5, 41, 68, 83, 89],
     [14, 26, 29, 53, 62, 101]]
  | 8 =>
    [[1, 7, 8, 23, 58, 61, 71],
     [14, 28, 49, 74, 85, 97],
     [11, 13, 55, 56, 70, 76, 80],
     [31, 32, 43, 46, 53, 82, 86],
     [2, 10, 17, 25, 67, 68],
     [37, 38, 88, 98, 101, 103, 104],
     [19, 20, 22, 59, 62, 64, 79],
     [47, 50, 52, 83, 89, 91],
     [4, 16, 41, 44, 73, 107],
     [29, 35, 40, 92, 95, 100, 106],
     [5, 26, 34, 65, 77, 94]]
  | 10 =>
    [[1, 7, 14, 17, 59, 73],
     [28, 29, 32, 91, 95, 107],
     [10, 23, 55, 65, 76, 77, 80],
     [19, 40, 58, 79, 82, 97],
     [31, 34, 37, 38, 50, 83, 100],
     [4, 11, 56, 62, 64, 67, 68],
     [35, 41, 46, 47, 49, 85, 92],
     [2, 5, 8, 13, 25, 70, 71],
     [16, 20, 22, 26, 61, 74],
     [52, 53, 94, 98, 101, 104, 106],
     [43, 44, 86, 88, 89, 103]]
  | 11 =>
    [[1, 16, 23, 56, 58, 71, 79],
     [14, 28, 80, 103, 106],
     [11, 17, 22, 25, 55, 65, 67],
     [8, 20, 40, 77, 82, 85],
     [5, 10, 59, 70, 73, 74, 76],
     [37, 41, 47, 52, 89, 94, 101],
     [4, 7, 35, 64, 104],
     [29, 46, 86, 88, 91, 92, 107],
     [2, 13, 19, 26, 61, 62, 68],
     [31, 32, 34, 38, 44, 83, 100],
     [43, 49, 50, 53, 95, 97, 98]]
  | 13 =>
    [[1, 20, 55, 58, 59, 70, 80],
     [28, 32, 34, 40, 44, 47, 107],
     [35, 41, 43, 46, 82, 92, 104],
     [5, 10, 11, 13, 64, 68, 74],
     [29, 37, 49, 50, 53, 83, 85],
     [38, 88, 91, 95, 98, 101, 103],
     [7, 19, 23, 26, 56, 71, 76],
     [8, 14, 16, 65, 67, 73, 77],
     [22, 52, 79, 97, 100],
     [2, 17, 62, 86, 89],
     [4, 25, 31, 61, 94, 106]]
  | 14 =>
    [[1, 2, 16, 22, 26, 59, 64],
     [28, 34, 49, 53, 100, 104],
     [14, 19, 55, 56, 70, 76, 80],
     [31, 32, 44, 46, 52, 82],
     [10, 25, 38, 41, 83, 86],
     [37, 50, 85, 91, 97, 98, 101],
     [23, 65, 67, 68, 71, 73, 79],
     [29, 35, 40, 43, 89, 103, 106],
     [11, 13, 17, 58, 61, 62, 77],
     [47, 88, 92, 94, 95, 107],
     [4, 5, 7, 8, 20, 74]]
  | 16 =>
    [[1, 5, 7, 13, 17, 20, 65],
     [28, 47, 82, 95, 97, 98, 103],
     [10, 55, 56, 61, 67, 77, 80],
     [29, 37, 50, 52, 86, 91, 106],
     [2, 58, 62, 64, 79],
     [11, 19, 22, 23, 25, 26, 76],
     [38, 40, 41, 46, 53, 92, 94],
     [4, 8, 14, 16, 68, 70, 73],
     [35, 43, 49, 89, 100, 101],
     [59, 71, 74, 83, 104],
     [31, 32, 34, 44, 85, 88, 107]]
  | 17 =>
    [[1, 14, 56, 67, 70, 77],
     [28, 40, 62, 74, 103],
     [4, 7, 11, 17, 19, 55, 59],
     [34, 41, 44, 47, 49, 82, 101],
     [8, 10, 16, 23, 58, 61, 80],
     [37, 38, 83, 85, 86, 89, 97],
     [13, 35, 50, 64, 76, 107],
     [32, 52, 53, 88, 91, 92, 104],
     [2, 5, 43, 46, 65, 71],
     [20, 22, 25, 26, 68, 73, 79],
     [29, 31, 94, 95, 98, 100, 106]]
  | 19 =>
    [[1, 4, 5, 11, 56, 67],
     [7, 28, 64, 70, 100, 106],
     [17, 20, 22, 25, 55, 62],
     [32, 37, 40, 43, 47, 82, 83],
     [10, 23, 58, 65, 77, 79, 80],
     [29, 86, 91, 92, 94, 97, 98],
     [2, 13, 14, 19, 26, 59, 73],
     [31, 38, 41, 46, 52, 53, 95],
     [8, 16, 61, 68, 71, 74, 76],
     [35, 85, 88, 101, 104, 107],
     [34, 44, 49, 50, 89, 103]]
  | 20 =>
    [[1, 14, 22, 25, 26, 55, 59],
     [28, 47, 50, 86, 94, 97, 98],
     [37, 38, 82, 85, 95, 101, 107],
     [10, 35, 41, 76, 79, 89],
     [23, 56, 64, 67, 68, 70, 80],
     [46, 49, 52, 62, 74, 91],
     [4, 5, 8, 11, 16, 19, 58],
     [2, 7, 13, 17, 61, 73, 77],
     [29, 40, 44, 83, 88, 100, 104],
     [20, 43, 65, 71, 106],
     [31, 32, 34, 53, 92, 103]]
  | 22 =>
    [[1, 11, 22, 61, 62, 68, 76],
     [10, 16, 28, 52, 70, 82, 106],
     [2, 4, 7, 8, 19, 55, 56],
     [29, 37, 86, 88, 100, 103, 107],
     [13, 26, 58, 64, 77, 79, 80],
     [31, 43, 53, 85, 91, 98, 101],
     [34, 40, 44, 46, 47, 50, 94],
     [17, 23, 25, 59, 67, 73, 74],
     [5, 20, 41, 83, 104],
     [38, 49, 89, 92, 95, 97],
     [14, 32, 35, 65, 71]]
  | 23 =>
    [[1, 20, 56, 61, 67, 68, 71],
     [2, 5, 26, 28, 34],
     [4, 16, 50, 53, 55, 86],
     [35, 38, 40, 52, 82, 104, 106],
     [10, 58, 62, 65, 73, 77, 79],
     [32, 37, 43, 44, 83, 85, 100],
     [8, 23, 25, 64, 74, 76, 80],
     [29, 31, 88, 89, 91, 94, 101],
     [13, 19, 92, 95, 98],
     [41, 46, 47, 49, 97, 103, 107],
     [7, 11, 14, 17, 22, 59, 70]]
  | 25 =>
    [[1, 14, 62, 65, 67, 68, 79],
     [28, 40, 44, 50, 52, 86, 88],
     [7, 17, 20, 22, 55, 59, 74],
     [32, 82, 94, 101, 104, 106, 107],
     [10, 11, 13, 16, 26, 71, 76],
     [4, 37, 70, 73, 85, 100],
     [25, 31, 34, 61, 64],
     [38, 83, 91, 95, 97, 98, 103],
     [5, 8, 19, 56, 58, 77],
     [35, 41, 43, 46, 47, 49, 89],
     [2, 23, 29, 53, 80, 92]]
  | 26 =>
    [[1, 25, 29, 53, 79, 83, 107],
     [28, 32, 38, 40, 43, 44, 104],
     [13, 16, 55, 61, 101],
     [2, 26, 52, 56, 80, 82, 106],
     [10, 11, 14, 22, 67, 74],
     [5, 17, 37, 49, 59, 71, 103],
     [4, 20, 58, 64, 65, 68, 70],
     [88, 89, 91, 92, 94, 95],
     [7, 19, 41, 47, 73, 76],
     [8, 23, 46, 62, 77, 85, 100],
     [31, 34, 35, 50, 86, 97, 98]]
  | _ => []

private def units0 : List ℕ := [1, 2, 4, 5, 7, 8]
private def units1 : List ℕ := [10, 11, 13, 14, 16, 17]
private def units2 : List ℕ := [19, 20, 22, 23, 25, 26]
private def units : List ℕ := units0 ++ units1 ++ units2

private theorem check_tables_0 : units0.all (fun C => check 8 C (tables C)) = true := by decide +kernel
private theorem check_tables_1 : units1.all (fun C => check 8 C (tables C)) = true := by decide +kernel
private theorem check_tables_2 : units2.all (fun C => check 8 C (tables C)) = true := by decide +kernel

private theorem check_tables : units.all (fun C => check 8 C (tables C)) = true := by
  simp [units, check_tables_0, check_tables_1, check_tables_2]

private lemma units_mem (n : Fin 27) (h : n.val % 3 ≠ 0) : n.val ∈ units := by
  have h' : ∀ n : Fin 27, n.val % 3 ≠ 0 → n.val ∈ units := by decide +kernel
  exact h' n h

private lemma residue_mul_nine : ∀ n : ZMod 27, 9 * n = 0 ∨ 9 * n = 9 ∨ 9 * n = 18 := by
  decide +kernel

private lemma normalize_residues : ∀ t i : ZMod 27, t * i = 1 →
    (t * 9 = 9 ∨ t * 9 = 18) ∧ (t * 18 = 9 ∨ t * 18 = 18) ∧ t.val % 3 ≠ 0 := by
  decide +kernel

/-- Eleven colours suffice if the first two coefficients have common 3-adic
valuation `r`, their sum has valuation `r+2`, and the remaining coefficient
has valuation `r-1` modulo four. -/
theorem avoidsThree_of_three_adic_gap {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b ≠ 0) (hv : vp 3 a = vp 3 b) (hgap : vp 3 (a+b) = vp 3 a + 2)
    (hperiod : vp 3 a % 4 = (vp 3 c + 1) % 4) : AvoidsThree a b c 11 := by
  let r := vp 3 a
  let s := vp 3 c
  let A := a / ((3 ^ r : ℕ) : ℤ)
  let B := b / ((3 ^ r : ℕ) : ℤ)
  let C := c / ((3 ^ s : ℕ) : ℤ)
  have hp : Nat.Prime 3 := by decide
  have hA : a = (3 : ℤ) ^ r * A := by
    simpa [A, r] using eq_pow_mul_ediv (pow_vp_dvd hp ha)
  have hB : b = (3 : ℤ) ^ r * B := by
    simpa [B] using eq_pow_mul_ediv ((pow_dvd_iff_le_vp hp hb r).mpr hv.le)
  have hC : c = (3 : ℤ) ^ s * C := by
    simpa [C, s] using eq_pow_mul_ediv (pow_vp_dvd hp hc)
  obtain ⟨ha', hva⟩ := vp_ediv_pow hp ha (k := r) le_rfl
  obtain ⟨hc', hvc⟩ := vp_ediv_pow hp hc (k := s) le_rfl
  have ua := isUnit_intCast_zmod_of_vp_zero (k := 3) hp ha' (by simpa [r] using hva)
  have uc := isUnit_intCast_zmod_of_vp_zero (k := 3) hp hc' (by simpa [s] using hvc)
  let U : (ZMod 27)ˣ := ua.unit
  let V : (ZMod 27)ˣ := uc.unit
  have hU : (U : ZMod 27) = A := ua.unit_spec
  have hV : (V : ZMod 27) = C := uc.unit_spec
  let t : ZMod 27 := ↑(U⁻¹)
  have ht : t * A = 1 := by rw [← hU]; exact Units.inv_mul U
  have hAB : a+b = (3 : ℤ) ^ r * (A+B) := by rw [hA, hB, mul_add]
  have hAB' : A+B ≠ 0 := by
    intro hh
    apply hab
    rw [hAB, hh, mul_zero]
  have hpow : vp 3 ((3 : ℤ) ^ r) = r := by
    have hpow' : vp 3 (((3 ^ r : ℕ) : ℤ)) = r := by
      rw [vp_natCast, hp.factorization_pow, Finsupp.single_eq_same]
    simpa using hpow'
  have hval : vp 3 (A+B) = 2 := by
    have hmul := vp_mul (p := 3) (pow_ne_zero r (by decide : (3 : ℤ) ≠ 0)) hAB'
    rw [← hAB, hgap, hpow] at hmul
    omega
  have hd : (9 : ℤ) ∣ A+B := (pow_dvd_iff_le_vp hp hAB' 2).mpr hval.ge
  have hnd : ¬ (27 : ℤ) ∣ A+B := fun h => by
    have := (pow_dvd_iff_le_vp hp hAB' 3).mp h
    omega
  obtain ⟨k, hk⟩ := hd
  have hk' : ((A+B : ℤ) : ZMod 27) = 9 * (k : ZMod 27) := by
    simpa using congrArg (Int.cast : ℤ → ZMod 27) hk
  have hnonzero : ((A+B : ℤ) : ZMod 27) ≠ 0 := fun h =>
    hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hres := (residue_mul_nine k).resolve_left (fun h => hnonzero (hk'.trans h))
  have H := normalize_residues t A ht
  have hsum : t * (B : ZMod 27) = 8 ∨ t * (B : ZMod 27) = 17 := by
    have hlinear : t * ((A+B : ℤ) : ZMod 27) = 1 + t * B := by push_cast; rw [mul_add, ht]
    rcases hres with hh | hh
    · rw [hk', hh] at hlinear
      rcases H.1 with h9 | h18
      · left; linear_combination h9 - hlinear
      · right; linear_combination h18 - hlinear
    · rw [hk', hh] at hlinear
      rcases H.2.1 with h9 | h18
      · left; linear_combination h9 - hlinear
      · right; linear_combination h18 - hlinear
  have checked := List.all_eq_true.mp check_tables
  rcases hsum with h8 | h17
  · let c' := (t * (C : ZMod 27)).val
    have hcc : (c' : ZMod 27) = t * C := ZMod.natCast_zmod_val _
    have hh : (t * (C : ZMod 27)) * ((V⁻¹ : (ZMod 27)ˣ) * U : (ZMod 27)ˣ) = 1 := by
      rw [← hV]
      change (↑(U⁻¹ * V) : ZMod 27) * ↑((U⁻¹ * V)⁻¹) = 1
      exact Units.mul_inv _
    have hci := units_mem ⟨c', ZMod.val_lt _⟩ (normalize_residues _ _ hh).2.2
    rw [hA, hB, hC]
    exact avoids_of_check (checked c' hci) hperiod ht h8 hcc.symm
  · let t' : ZMod 27 := 8 * t
    have h817 : (8 : ZMod 27) * 17 = 1 := by decide
    have htB : t' * B = 1 := by
      dsimp only [t']
      rw [mul_assoc, h17, h817]
    have htA : t' * A = 8 := by
      dsimp only [t']
      rw [mul_assoc, ht, mul_one]
    let c' := (t' * (C : ZMod 27)).val
    have hcc : (c' : ZMod 27) = t' * C := ZMod.natCast_zmod_val _
    have hh : (t' * (C : ZMod 27)) * (17 * ((V⁻¹ : (ZMod 27)ˣ) * U : (ZMod 27)ˣ)) = 1 := by
      dsimp only [t']
      have hunit : (t * (C : ZMod 27)) * ((V⁻¹ : (ZMod 27)ˣ) * U : (ZMod 27)ˣ) = 1 := by
        rw [← hV]
        change (↑(U⁻¹ * V) : ZMod 27) * ↑((U⁻¹ * V)⁻¹) = 1
        exact Units.mul_inv _
      linear_combination h817 + 8 * 17 * hunit
    have hci := units_mem ⟨c', ZMod.val_lt _⟩ (normalize_residues _ _ hh).2.2
    rw [hA, hB, hC]
    exact avoidsThree_swap₁₂ (avoids_of_check (checked c' hci) hperiod htB htA hcc.symm)

theorem minColours_le_11_of_three_adic_gap {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a+b ≠ 0) (hv : vp 3 a = vp 3 b)
    (hgap : vp 3 (a+b) = vp 3 a + 2) (hperiod : vp 3 a % 4 = (vp 3 c + 1) % 4) :
    minColours ![a,b,c] ≤ 11 :=
  minColours_le_of_avoids ((avoidsColoring_iff_avoidsThree a b c 11).mpr
    (avoidsThree_of_three_adic_gap ha hb hc hab hv hgap hperiod))

end TruthMines.RadoBoundedness.TernarySignatures
