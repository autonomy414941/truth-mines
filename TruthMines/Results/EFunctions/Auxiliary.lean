module

public import TruthMines.Results.EFunctions.Minimal
public import TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints
public import TruthMines.Results.EFunctions.Arithmetic

/-! # Auxiliary polynomials with small integral divided-power coefficients -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Finset
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints (small_solution)

variable {I L : Type} {N : ℕ}

def Small (p : I → Poly) (B : ℝ) : Prop := ∀ i n, ‖jet n (p i)‖ ≤ B

def Integral (p : I → Poly) (d : ℕ) : Prop := ∀ i n, (d : ℚ) * jet n (p i) ∈ integers

private def mon (k : ℕ) : Poly := Polynomial.monomial k (1 / (k ! : ℚ))

private lemma jet_mon (i k : ℕ) : jet i (mon k) = if k = i then 1 else 0 := by
  rw [jet_apply, Polynomial.coeff_coe, mon, Polynomial.coeff_monomial]
  split
  · subst k
    field_simp
  · rw [mul_zero]

variable [DecidableEq I]

private def atom (j : I × Fin N) := mon j.2.val • unitFrame j.1

private lemma atom_good {f : Test I} {d n : ℕ} {H : ℝ} (hd : (d : ℝ) ≤ H^(n+1)) (hH : 1 ≤ H)
    (j : I × Fin N) (hc : Clears d n (f (unitFrame j.1)))
    (hb : ∀ i, ‖jet i (f (unitFrame j.1))‖ ≤ H^(i+1)) :
    (d : ℚ) * jet n (f (atom j)) ∈ integers ∧
      ‖(d : ℚ) * jet n (f (atom j))‖ ≤ (2*H*H)^(n+1) := by
  rw [atom, map_smul]
  change (d : ℚ) * jet n (↑(mon j.2.val) * f (unitFrame j.1)) ∈ integers ∧
    ‖(d : ℚ) * jet n (↑(mon j.2.val) * f (unitFrame j.1))‖ ≤ _
  have h₁ : Clears 1 n (mon j.2.val) := by intro i _; rw [jet_mon]; split <;> simp
  have h₂ : ∀ i ≤ n, ‖jet i (mon j.2.val)‖ ≤ 1 := by intro i _; rw [jet_mon]; split <;> simp
  have h₃ : ∀ i ≤ n, ‖jet i (f (unitFrame j.1))‖ ≤ H^(n+1) :=
    fun i hi => (hb i).trans (pow_le_pow_right₀ hH (by omega))
  refine ⟨by simpa only [one_mul] using h₁.mul hc n le_rfl,?_⟩
  rw [norm_mul, norm_nat, mul_comm, mul_pow, mul_pow]
  have h := norm_jet_mul h₂ h₃
  rw [mul_one] at h
  exact mul_le_mul (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity))) hd
    (by positivity) (by positivity)

variable [Fintype I]

private def assemble (x : I × Fin N → ℤ) := ∑ j, (x j : ℚ) • atom j

private lemma assemble_image (f : Test I) (x : I × Fin N → ℤ) (n : ℕ) :
    jet n (f (assemble x)) = ∑ j, jet n (f (atom j)) * x j := by
  simp only [assemble, map_sum, LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm]

private lemma assemble_jet (x : I × Fin N → ℤ) (i : I) (n : ℕ) :
    jet n (assemble x i) = if h : n < N then (x (i,⟨n,h⟩) : ℚ) else 0 := by
  change jet n (coord i (assemble x)) = _
  rw [assemble_image, Fintype.sum_prod_type, sum_eq_single i]
  · simp only [coord_apply, atom, unitFrame, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, jet_mon]
    split
    · next hn =>
      rw [sum_eq_single (⟨n,hn⟩ : Fin N)]
      · simp
      · intro j _ hj
        simp [show j.val ≠ n from fun hz => hj (Fin.ext hz)]
      · simp
    · next hn =>
      exact sum_eq_zero fun j _ => by simp [show j.val ≠ n by omega]
  · intro j _ hj
    simp [coord_apply, atom, unitFrame, hj.symm]
  · simp

private lemma assemble_good {B : ℝ} {x : I × Fin N → ℤ} (hx : x ≠ 0) (hB : 0 ≤ B)
    (hb : ∀ j, ‖(x j : ℚ)‖ ≤ B) :
    assemble x ≠ 0 ∧ DegreeBound (assemble x) N ∧ Integral (assemble x) 1 ∧ Small (assemble x) B := by
  refine ⟨?_,fun i => ?_,fun i n => ?_,fun i n => ?_⟩
  · intro h
    apply hx
    funext j
    have hh := assemble_jet x j.1 j.2.val
    simpa [h] using hh.symm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [← Polynomial.coeff_coe, ← jet_zero, assemble_jet, dite_eq_right (by omega)]
  · rw [assemble_jet, Nat.cast_one, one_mul]
    split
    · exact intCast_mem _ _
    · exact zero_mem _
  · rw [assemble_jet]
    split
    · exact hb _
    · simpa

theorem auxiliary {w : L → ℕ} {u : I → L} {f : L → Test I} {R : ℕ}
    (hu : Optimal f w u) (hf : ∀ l p, Arithmetic (f l p))
    (hr : R * (∑ i, w (u i)) < Fintype.card I * N) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℕ, 0 < t → ∃ p : I → Poly, p ≠ 0 ∧
      DegreeBound p (N*t) ∧ Integral p 1 ∧ Small p (B^t) ∧
      Vanishes f w (R*t) (ord (testDet f unitFrame u)) p := by
  let c (a : I × I) := f (u a.1) (unitFrame a.2)
  obtain ⟨H,hH⟩ := family_height (f := c) fun _ => hf _ _
  have hp := hH.one
  obtain ⟨m,hm⟩ := Finite.exists_le fun i => w (u i)
  have he : 1 ≤ 2*H*H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hp
  obtain ⟨B,hB,h⟩ := small_solution hr (one_le_pow₀ (n := R*m) he)
  choose d hd hb hc using hH.den
  refine ⟨B,hB,fun t ht => ?_⟩
  let S := Σ i : I, Fin (R*t*w (u i))
  let T := I × Fin (N*t)
  let a (i : S) (j : T) := (d i.2.val : ℚ) * jet i.2.val (f (u i.1) (atom j))
  have hs : Fintype.card S = R * (∑ i, w (u i)) * t := by
    simp only [S, Fintype.card_sigma, Fintype.card_fin, ← mul_sum]; ring
  have ht' : Fintype.card T = Fintype.card I * N * t := by
    simp [T, mul_assoc]
  have hg (i : S) (j : T) := atom_good (f := f (u i.1)) (hb i.2.val) hp j
    (hc i.2.val (i.1,j.1)) (hH.norm (i.1,j.1))
  have ha (i : S) (j : T) : ‖a i j‖ ≤ ((2*H*H)^(R*m))^t := by
    rw [← pow_mul, mul_right_comm R m t]
    exact (hg i j).2.trans (pow_le_pow_right₀ he
      (i.2.isLt.trans_le (Nat.mul_le_mul_left _ (hm _))))
  obtain ⟨x,hx,hb',hz⟩ := h t ht S T hs ht' a (fun i j => (hg i j).1) ha
  obtain ⟨hn,hdeg,hi,hsm⟩ := assemble_good hx (zero_le_one.trans (one_le_pow₀ hB)) hb'
  refine ⟨assemble x,hn,hdeg,hi,hsm,hu.transfer fun i => X_pow_dvd_iff.mpr fun k hk => ?_⟩
  rw [← jet_zero, assemble_image]
  have hd' : (d k : ℚ) ≠ 0 := by exact_mod_cast (hd k).ne'
  apply mul_left_cancel₀ hd'
  rw [mul_zero, mul_sum]
  simpa only [a,mul_assoc] using hz ⟨i,k,hk⟩

end TruthMines.EFunctions
