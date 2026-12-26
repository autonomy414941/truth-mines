module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Simultaneous rounding for small tests

Quantize a vector of nonnegative means by pigeonholing fractional
parts. One multiplier works for every test of a bounded size. An
approximate equation with enough accuracy becomes an exact equation
with nonnegative integer coefficients.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.OrbitReset

variable {r b : ℕ}

private lemma common_multiplier (f : Fin r → ℚ) (hf : ∀ i, 0 ≤ f i)
    {M : ℕ} (hm : 0 < M) :
    ∃ (j : ℕ) (u : Fin r → ℤ), 0 < j ∧ j ≤ M^r ∧
      (∀ i, 0 ≤ u i) ∧ ∀ i, |(j:ℚ)*f i-u i| ≤ 1/M := by
  let frac (j : Fin (M^r+1)) (i) := Int.fract ((j.val:ℚ)*f i)
  have hM : (0:ℚ) < M := by positivity
  have bound (j i) : ⌊(M:ℚ)*frac j i⌋₊ < M := by
    rw [Nat.floor_lt (mul_nonneg hM.le (Int.fract_nonneg _))]
    exact mul_lt_of_lt_one_right hM (Int.fract_lt_one _)
  let bin (j) (i) : Fin M := ⟨_,bound j i⟩
  have hc : Fintype.card (Fin r → Fin M) < Fintype.card (Fin (M^r+1)) := by simp
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hc
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm he.symm (lt_of_le_of_ne (le_of_not_gt hab) hne.symm)
  let u (i) := ⌊(b.val:ℚ)*f i⌋ - ⌊(a.val:ℚ)*f i⌋
  have hab' : a.val < b.val := hab
  refine ⟨b.val-a.val,u,by omega,by omega,fun i =>
    sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hab'.le) (hf i))),?_⟩
  intro i
  have he' : ⌊(M:ℚ)*frac a i⌋₊ = ⌊(M:ℚ)*frac b i⌋₊ :=
    congrArg Fin.val (congrFun he i)
  have ha := Nat.floor_le (mul_nonneg hM.le (show 0 ≤ frac a i from Int.fract_nonneg _))
  have hb := Nat.floor_le (mul_nonneg hM.le (show 0 ≤ frac b i from Int.fract_nonneg _))
  have ha' := Nat.lt_floor_add_one ((M:ℚ)*frac a i)
  have hb' := Nat.lt_floor_add_one ((M:ℚ)*frac b i)
  rw [he'] at ha ha'
  have eq : ((↑(b.val-a.val):ℚ)*f i-u i) = frac b i - frac a i := by
    simp only [u,frac,Int.fract,Nat.cast_sub hab'.le,Int.cast_sub]
    ring
  rw [eq,abs_le,← neg_div,div_le_iff₀ hM,le_div_iff₀ hM]
  constructor <;> linarith only [ha,hb,ha',hb']

theorem round_tests (y : Fin r → ℚ) (hy : ∀ i, 0 ≤ y i) (b : ℕ)
    {Z E : ℚ} (hZ : 0 < Z) (hlarge : 4*(↑(2*b+2:ℕ):ℚ)^r * E ≤ Z) :
    ∃ (j : ℕ) (u : Fin r → ℤ), 0 < j ∧ (∀ i, 0 ≤ u i) ∧
      ∀ {Q : Type*} (o : Q → Fin r) (I : Finset Q), #I ≤ b →
        |(∑ x ∈ I, y (o x)) - Z| ≤ E → (∑ x ∈ I, u (o x)) = j := by
  let M := 2*b+2
  have hm : 0 < M := by unfold M; omega
  have hM : (0:ℚ) < M := by positivity
  obtain ⟨j,u,hj,hl,hu,ha⟩ := common_multiplier (fun i => y i/Z)
    (fun i => div_nonneg (hy i) hZ.le) hm
  refine ⟨j,u,hj,hu,?_⟩
  intro Q o I hi he
  have hv : |(∑ x ∈ I, (u (o x):ℚ)) - j| < 1 := by
    have hh : |(j:ℚ)*(∑ x ∈ I, y (o x))/Z - ∑ x ∈ I, (u (o x):ℚ)| ≤ 1/2 := by
      rw [mul_sum,sum_div,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans ?_
      have ht (x) (_ : x ∈ I) : |(j:ℚ)*y (o x)/Z-u (o x)| ≤ 1/M := by
        rw [mul_div_assoc]
        exact ha _
      have hv := sum_le_card_nsmul I _ _ ht
      rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hv
      refine hv.trans ((div_le_iff₀ hM).mpr ?_)
      have h' : (2:ℚ)*#I ≤ M := by exact_mod_cast (show 2*#I ≤ M by unfold M; omega)
      linarith only [h']
    have hw : |(j:ℚ)*(∑ x ∈ I, y (o x))/Z - j| ≤ 1/4 := by
      rw [div_sub' hZ.ne',mul_comm Z (↑j:ℚ),← mul_sub,abs_div,abs_of_pos hZ,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ hZ]
      have h' : (j:ℚ) ≤ (M:ℚ)^r := by exact_mod_cast hl
      have hh := mul_le_mul h' he (abs_nonneg _) (by positivity)
      change 4*(M:ℚ)^r*E ≤ Z at hlarge
      linarith only [hh,hlarge]
    rw [abs_lt]
    obtain ⟨ha',ha''⟩ := abs_le.mp hh
    obtain ⟨hb',hb''⟩ := abs_le.mp hw
    constructor <;> linarith only [ha',ha'',hb',hb'']
  have hz : |(∑ x ∈ I, u (o x)) - (j:ℤ)| < 1 := by exact_mod_cast hv
  rw [abs_lt] at hz
  omega

end TruthMines.Results.OrbitReset
