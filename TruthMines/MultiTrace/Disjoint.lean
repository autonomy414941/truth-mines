module

public import TruthMines.MultiTrace.Condition

/-!
# Probabilities of disjointness and of a second missed comparison
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

def base := p.d * (2-p.d)
def remainder := p.d + (1-p.d)*p.d^2

lemma miss_product (a : Mark t) :
    misses (p.column t) a = ∏ i, if a i then p.d else 1 := by
  let f (i : Fin t) (b : Bool) : ℝ := if a i = true → b = false then 1 else 0
  have he (b : Mark t) : separate a b = ∏ i, f i (b i) := by
    by_cases h : apart a b
    · rw [separate,ite_eq_left h]
      unfold apart at h
      simpa [f,prod_ite_zero] using h
    rw [separate,ite_eq_right h]
    unfold apart at h
    simp [f,prod_ite_zero,h]
  have hh (i : Fin t) :
      p.d * f i false + (1-p.d) * f i true = if a i then p.d else 1 := by
    cases ha : a i <;> simp [f,ha]
  rw [misses,funext he,p.column_product f]
  simp only [hh]

lemma miss_mean (t : ℕ) : pairChance (p.column t) = p.base^t := by
  let f (_ : Fin t) (b : Bool) : ℝ := if b then p.d else 1
  change (p.column t).E (misses (p.column t)) = _
  have he : misses (p.column t) = fun a => ∏ i, f i (a i) := funext (p.miss_product)
  rw [he,p.column_product f]
  simp [f,base,show p.d+(1-p.d)*p.d = p.d*(2-p.d) by ring]

lemma miss_second (t : ℕ) : second (p.column t) = p.remainder^t := by
  let f (_ : Fin t) (b : Bool) : ℝ := (if b then p.d else 1)^2
  have he (a : Mark t) : (misses (p.column t) a)^2 = ∏ i, f i (a i) := by
    rw [miss_product,← prod_pow]
  simp only [second,he,p.column_product f]
  simp [f,remainder]

lemma active_misses (ht : 0 < t) (a : Mark t) :
    misses (p.column t) a = p.d^t + (1-p.d^t)*misses (p.active ht) a := by
  have he : separate a (blank t) = 1 := ite_eq_left (show apart a (blank t) from fun _ _ => rfl)
  rw [misses,column_split p ht,he,mul_one]
  rfl

lemma misses_le (ht : 0 < t) (a : Mark t) :
    misses (p.active ht) a ≤ misses (p.column t) a := by
  have hu : misses (p.active ht) a ≤ 1 :=
    (p.active ht).upper (fun _ => by unfold separate; split <;> norm_num)
  rw [active_misses p ht]
  linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg p.pos.le t)]

lemma misses_bound (ht : 0 < t) (a : Mark t) (ha : a ≠ blank t) :
    misses (p.active ht) a ≤ p.d := by
  obtain ⟨i,hi⟩ : ∃ i, a i = true := by
    by_contra! h
    exact ha (funext fun i => Bool.eq_false_iff.mpr (h i))
  apply (p.misses_le ht a).trans
  apply le_trans _ (show (p.column t).E (fun b => if b i then 0 else 1) = p.d by
    rw [p.column_bit i (fun b => if b then 0 else 1)]
    simp).le
  apply Experiment.mono
  intro b
  rw [separate]
  split
  next h => simp [h i hi]
  split <;> norm_num

lemma active_pair (ht : 0 < t) :
    (1-p.d^t)^2 * pairChance (p.active ht) = p.base^t - 2*p.d^t + (p.d^t)^2 := by
  have hh : misses (p.column t) (blank t) = 1 := by simp [miss_product,blank]
  have he : (p.column t).E (misses (p.column t)) = p.base^t := p.miss_mean _
  rw [column_split p ht,hh] at he
  have hm : (p.active ht).E (misses (p.column t)) =
      p.d^t + (1-p.d^t)*pairChance (p.active ht) := by
    have hu : misses (p.column t) = fun a => p.d^t + (1-p.d^t)*misses (p.active ht) a :=
      funext (p.active_misses ht)
    rw [hu,Experiment.add,Experiment.mul,Experiment.const]
    rfl
  rw [hm] at he
  linarith only [he]

lemma active_second (ht : 0 < t) : (1-p.d^t) * second (p.active ht) ≤ p.remainder^t := by
  rw [← miss_second,second,second,column_split p ht]
  apply le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg p.pos.le t) (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (p.survives ht).le
  exact Experiment.mono _ fun a => pow_le_pow_left₀ (misses_nn _ _) (p.misses_le ht a) 2

end Parameter

end

end TruthMines.MultiTrace
