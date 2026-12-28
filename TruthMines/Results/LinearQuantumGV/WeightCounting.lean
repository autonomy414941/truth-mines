module
public import TruthMines.Results.LinearQuantumGV.FiniteCounting
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

theorem hammingNorm_sum_indicator {I α : Type*} [Fintype I] [Zero α] [DecidableEq α]
    (x : I → α) : hammingNorm x = ∑ i : I, if x i ≠ 0 then 1 else 0 := by
  classical
  rw [hammingNorm, Finset.card_filter]

theorem generating_weight {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Zero α] [DecidableEq α] (t : ℝ) :
    (∑ x : I → α, t ^ hammingNorm x) =
      (1 + ((Fintype.card α : ℝ)-1)*t)^Fintype.card I := by
  classical
  have hpow (x : I → α) : t^hammingNorm x =
      ∏ i : I, if x i=0 then 1 else t := by
    rw [hammingNorm_sum_indicator,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : x i=0 <;> simp [h]
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun (_ : I) (a : α) => if a=0 then (1:ℝ) else t)]
  have hsum : (∑ a : α, if a=0 then (1 : ℝ) else t) =
      1+((Fintype.card α : ℝ)-1)*t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : α))]
    simp only [if_pos rfl]
    congr 1
    have h : ∑ a ∈ (univ.erase (0 : α)), (if a=0 then (1 : ℝ) else t) =
        ∑ _a ∈ (univ.erase (0 : α)), t := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [(Finset.mem_erase.mp ha).1]
    rw [h,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Nat.cast_sub (Fintype.card_pos (α := α))]
    norm_num
  simp [hsum]

/-- Elementary generating-function bound for the true Hamming ball. -/
theorem card_weight_le {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Zero α] [DecidableEq α] (b t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    (#{x : I → α | (hammingNorm x : ℝ)≤b} : ℝ) ≤
      (1+((Fintype.card α : ℝ)-1)*t)^Fintype.card I / t^b := by
  classical
  have ht' : 0 < t^b := Real.rpow_pos_of_pos ht _
  apply (le_div_iff₀ ht').2
  let S := univ.filter (fun x : I → α => (hammingNorm x : ℝ)≤b)
  have h : (S.card : ℝ)* t^b = ∑ x ∈ S,t^b := by simp
  change (S.card : ℝ)* t^b ≤ _
  rw [h,← generating_weight (I:=I) (α:=α) t]
  calc _ ≤ ∑ x ∈ S, t^hammingNorm x := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => by positivity)

theorem fraction_binary_weight_le {I : Type*} [Fintype I] [DecidableEq I] (b : ℝ) :
    fraction (fun x : I → Bit => (hammingNorm x : ℝ)≤b) ≤
      (2:ℝ)^b * (3/4:ℝ)^Fintype.card I := by
  classical
  rw [fraction_eq_filter]
  have h := card_weight_le (I:=I) (α:=Bit) b (1/2) (by norm_num) (by norm_num)
  have h' : (#{x : I → Bit | (hammingNorm x : ℝ)≤b} : ℝ) ≤
      (3/2:ℝ)^Fintype.card I / (1/2:ℝ)^b := by
    norm_num [ZMod.card] at h ⊢
    exact h
  calc
    _ ≤ ((3/2:ℝ)^Fintype.card I / (1/2:ℝ)^b) / Fintype.card (I → Bit) := by
      gcongr
    _ = _ := by
      rw [Fintype.card_fun,ZMod.card,Nat.cast_pow]
      have hr : (1/2:ℝ)^b = (2:ℝ)^(-b) := by rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num)]
      rw [hr,Real.rpow_neg (by norm_num),div_inv_eq_mul]
      calc _ = (2:ℝ)^b * ((3/2:ℝ)^Fintype.card I / 2^Fintype.card I) := by ring
           _ = _ := by rw [← div_pow]; norm_num

/-- Coordinatewise conversion between the pair of binary words and the
four-letter Pauli alphabet. -/
def pauliWordEquiv (n : ℕ) : PauliLabel n ≃ (Fin n → Bit × Bit) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i => (p i).1,fun i => (p i).2)
  left_inv p := by cases p; rfl
  right_inv p := by funext i; rfl

theorem pauli_ball_bound (n : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ' : δ<3/4) :
    (#{p : PauliLabel n | (pauliWeight p : ℝ) ≤ δ*(n:ℝ)} : ℝ) ≤
      Real.exp ((n:ℝ)*(Real.binEntropy δ+δ*Real.log 3)) := by
  classical
  let t := δ/(3*(1-δ))
  have hδ1 : 0<1-δ := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have ht1 : t≤1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0<3*(1-δ))).2
    linarith
  have hcard : #{p : PauliLabel n | (pauliWeight p : ℝ) ≤ δ*(n:ℝ)} =
      #{p : Fin n → Bit × Bit | (hammingNorm p : ℝ) ≤ δ*(n:ℝ)} := by
    apply Finset.card_bij (fun p _ => pauliWordEquiv n p)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [pauliWeight,pauliWordEquiv] using (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      exact (pauliWordEquiv n).injective h
    · intro q hq
      refine ⟨(pauliWordEquiv n).symm q,?_,(pauliWordEquiv n).apply_symm_apply q⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [pauliWeight,pauliWordEquiv] using (Finset.mem_filter.mp hq).2⟩
  rw [hcard]
  have h := card_weight_le (I:=Fin n) (α:=Bit×Bit) (δ*(n:ℝ)) t ht ht1
  have h4 : (#{p : Fin n → Bit × Bit | (hammingNorm p : ℝ) ≤ δ*(n:ℝ)} : ℝ) ≤
      (1+3*t)^n / t^(δ*(n:ℝ)) := by norm_num [Fintype.card_prod,ZMod.card] at h ⊢; exact h
  refine h4.trans_eq ?_
  have h1 : 1+3*t = (1-δ)⁻¹ := by
    dsimp [t]
    field_simp [ne_of_gt hδ1]
    ring
  have htlog : Real.log t = Real.log δ-Real.log 3-Real.log (1-δ) := by
    dsimp [t]
    rw [Real.log_div (ne_of_gt hδ) (by positivity),Real.log_mul (by norm_num) (ne_of_gt hδ1)]
    ring
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by positivity : 0<1+3*t),
    Real.rpow_def_of_pos ht,← Real.exp_sub,h1,Real.log_inv,htlog]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def]
  congr 1
  ring

end TruthMines.Results.LinearQuantumGV
