module

public import TruthMines.Results.EFunctions.ScalarAuxiliary
public import TruthMines.Results.EFunctions.Translate

/-!
# Detecting derivative values at singular points

If a functional kills the first jets of the auxiliary form, the
Wronskian forces it to kill the initial jets of every component.
No division by the leading polynomial at the point is involved.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix PowerSeries Finset

lemma shift_order {p : Poly} (hp : p ≠ 0) :
    shift p ≠ 0 ∧ ord (shift p) = p.rootMultiplicity 1 := by
  have hn := mt (Polynomial.taylor_eq_zero 1 p).mp hp
  rw [shift_eq, ord_poly hn]
  exact ⟨mt Polynomial.coe_eq_zero_iff.mp hn, by
    simp [Polynomial.rootMultiplicity_eq_natTrailingDegree,Polynomial.taylor_apply]⟩

lemma jet_dvd {x : Series} {n : ℕ} : X^n ∣ x ↔ ∀ m < n, jet m x = 0 := by
  simp only [X_pow_dvd_iff,jet_zero]

variable {d : ℕ} {F : Fin d → Series} {g : Poly} {A : Matrix (Fin d) (Fin d) Poly}
    {p : Fin d → Poly} {φ : ℂ →ₗ[ℚ] ℚ}

lemma Solution.dvd_iter (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    {n : ℕ} (h : X^n ∣ translate φ (testRow F p)) (k : ℕ) :
    X^(n-k) ∣ translate φ (testRow F ((Connection.coordinates g Aᵀ).op^[k] p)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    by_cases hn : n ≤ k
    · simp [Nat.sub_eq_zero_of_le (show n ≤ k+1 by omega)]
    rw [Function.iterate_succ_apply', hs.op, translate_smul _ (testRow_arithmetic hf _).deriv,
      translate_deriv]
    rw [show n-k = n-(k+1)+1 by omega] at ih
    exact dvd_mul_of_dvd_right (dvd_deriv ih) _

lemma matrix_dvd {n : ℕ} (M : Matrix (Fin d) (Fin d) Series) (y : Fin d → Series)
    (h : ∀ j, X^n ∣ (M *ᵥ y) j) (i : Fin d) : X^n ∣ M.det * y i := by
  have he : M.adjugate *ᵥ M *ᵥ y = M.det • y := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  change X^n ∣ (M.det • y) i
  rw [← he,mulVec,dotProduct]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

theorem detects_derivatives (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    {t : ℕ}
    (hW : (wronskian (Connection.coordinates g Aᵀ) p).det ≠ 0)
    (hK : (wronskian (Connection.coordinates g Aᵀ) p).det.rootMultiplicity 1 < 2*t)
    (h : ∀ k < 3*t, φ (value (derivative^[k] (testRow F p))) = 0) :
    ∀ i m, m + d ≤ t → φ (value (derivative^[m] (F i))) = 0 := by
  let W := wronskian (Connection.coordinates g Aᵀ) p
  let M := shift.mapMatrix W
  let y (i) := translate φ (F i)
  have he : M.det = shift W.det := (shift.map_det _).symm
  have hd : X^(3*t) ∣ translate φ (testRow F p) :=
    jet_dvd.mpr fun k hk => by rw [jet_translate]; exact h k hk
  have ha (j : Fin d) : X^(3*t-d) ∣ (M *ᵥ y) j := by
    have hu := hs.dvd_iter hf hd j.val
    rw [translate_testRow φ hf] at hu
    exact (pow_dvd_pow _ (Nat.sub_le_sub_left j.isLt.le _)).trans hu
  intro i m hm
  rw [← jet_translate]
  change jet m (y i) = 0
  by_cases hy : y i = 0
  · rw [hy,map_zero]
  have hb := matrix_dvd M y ha i
  rw [he] at hb
  obtain ⟨hn,ho⟩ := shift_order hW
  rw [← le_ord (mul_ne_zero hn hy), ord_mul hn hy,ho] at hb
  exact jet_dvd.mp ((le_ord hy).mp (le_refl _)) m (by omega)

end TruthMines.EFunctions
