module

public import TruthMines.Results.EFunctions.Simultaneous
public import TruthMines.Results.EFunctions.JetMatrix

/-! # Heights of projections of polynomial linear forms at 1 -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Filter Finset
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)

variable {I : Type} {p : I → Poly} {B H : ℝ} {D : ℕ}

lemma jet_iterate (x : Series) (m k : ℕ) :
    jet m (derivative^[k] x) = jet (m+k) x := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', jet_derivative, ih, add_right_comm, ← Nat.add_assoc]

lemma shift_height (h : Integral p 1) (hn : DegreeBound p D) (hs : Small p B)
    (hB : 0 ≤ B) (i : I) (k : ℕ) :
    (D ! : ℚ) * jet k (shift (p i)) ∈ integers ∧ ‖jet k (shift (p i))‖ ≤ B * Real.exp 1 := by
  let v (i : I) := Polynomial.derivative^[k] (p i)
  have he (j : I) : (v j : Series) = derivative^[k] (p j : Series) := by
    unfold v
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        ← derivative_coe,ih]
  have hv : DegreeBound v D := fun j =>
    (Polynomial.natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (hn j))
  have hi : Integral v 1 := fun j n => by rw [he,jet_iterate]; exact h j _
  have hx : jet k (shift (p i)) = atOne v i := by
    have hh : shift (v i) = derivative^[k] (shift (p i)) := by
      unfold v
      clear hi hv he
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
          ← shift_deriv,ih]
    rw [atOne,← shift_at_zero,hh,← coeff_zero_eq_constantCoeff]
    simpa [jet_apply] using (jet_iterate (shift (p i)) 0 k).symm
  rw [hx]
  refine ⟨by simpa using hi.eval hv i,?_⟩
  have hh (n : ℕ) : ‖jet n (v i)‖ ≤ B * 1^n := by
    rw [he, jet_iterate,one_pow,mul_one]
    exact hs _ _
  have ha := weighted_tail (t := 1) (s := 0) (H := 0) (by decide)
    hB zero_le_one (arithmetic_poly (v i)) hh (by simp)
  rw [value_poly,rat_norm] at ha
  simpa [atOne] using ha

variable {x y : Series} {a b : ℚ} {n : ℕ}

lemma scaled_jet_mul
    (hx : ∀ i ≤ n, a * jet i x ∈ integers ∧ ‖a * jet i x‖ ≤ B)
    (hy : ∀ i ≤ n, b * jet i y ∈ integers ∧ ‖b * jet i y‖ ≤ H) :
    a * b * jet n (x*y) ∈ integers ∧ ‖a * b * jet n (x*y)‖ ≤ 2^n * B * H := by
  have he : a*b*jet n (x*y) = jet n ((a • x)*(b • y)) := by
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [he]
  refine ⟨?_,norm_jet_mul (fun i hi => by rw [map_smul]; exact (hx i hi).2)
    (fun i hi => by rw [map_smul]; exact (hy i hi).2)⟩
  rw [jet_mul]
  apply integers.sum_mem
  intro i hi
  rw [map_smul,map_smul]
  exact integers.mul_mem (integers.mul_mem (natCast_mem _ _) (hx i (by simpa using hi)).1)
    (hy _ (Nat.sub_le _ _)).1

variable [Fintype I] {F : I → Series} {«φ» : ℂ →ₗ[ℚ] ℚ}

theorem projection_height (hf : ∀ i, Arithmetic (F i))
    (h : Integral p 1) (hn : DegreeBound p D) (hs : Small p B) (hB : 0 ≤ B)
    {q : ℚ} (hq : ∀ i m, m ≤ n → q * jet m (translate «φ» (F i)) ∈ integers ∧
      ‖q * jet m (translate «φ» (F i))‖ ≤ H) :
    (D ! : ℚ) * q * «φ» (atOneJet (testRow F p) n) ∈ integers ∧
    ‖(D ! : ℚ) * q * «φ» (atOneJet (testRow F p) n)‖ ≤
      Fintype.card I * (2^n * ((D ! : ℝ) * (B * Real.exp 1)) * H) := by
  have hh (i : I) (m : ℕ) (_ : m ≤ n) :
      (D ! : ℚ) * jet m (shift (p i)) ∈ integers ∧
      ‖(D ! : ℚ) * jet m (shift (p i))‖ ≤ (D ! : ℝ) * (B * Real.exp 1) :=
    ⟨(shift_height h hn hs hB i m).1,by
      rw [norm_mul,norm_nat]
      exact mul_le_mul_of_nonneg_left (shift_height h hn hs hB i m).2 (by positivity)⟩
  rw [atOneJet,← jet_translate,translate_testRow «φ» hf,map_sum,mul_sum]
  constructor
  · exact integers.sum_mem fun i _ => (scaled_jet_mul (hh i) (hq i)).1
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (norm_sum_le_of_le univ (fun i _ => (scaled_jet_mul (hh i) (hq i)).2))

end TruthMines.EFunctions
