module

public import TruthMines.Results.PopulationTrace.Propagation

/-!
# Evaluating low-rank source observables using only query probabilities
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

open SyncTrace

def readTrace (p : Parameter) (x : Bits) : Signal →ₗ[ℂ] ℂ where
  toFun := cm (trace p x)
  map_add' := cm_add _
  map_smul' := cm_mul _

def evaluate (p : Parameter) (T : Finset Bits) (w : Bits → ℝ) : Signal →ₗ[ℂ] ℂ :=
  ∑ x ∈ T, (w x : ℂ) • readTrace p x

def moments (p : Parameter) (q : Query) (x : Bits) : ℝ := (trace p x).E (feature q)

lemma evaluate_query (p : Parameter) (T : Finset Bits) (w : Bits → ℝ) (q : Query) :
    evaluate p T w (indicator q) = ↑(∑ x ∈ T, w x * moments p q x) := by
  simp only [evaluate,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]
  exact sum_congr rfl fun x _ => congrArg (fun z : ℂ => (w x:ℂ)*z)
    (cm_real (trace p x) (feature q))

lemma read_assembled (p : Parameter) (f : Signal) (hx : x.length ≤ n) :
    readTrace p x (assembled p n f) = f x := by
  change cm _ _ = _
  rw [← unbiased p f x]
  apply Complex.ext
  · exact econgr (P := trace p x) fun u hu => congrArg Complex.re (assembled_eq p f ((trace_le hu).trans hx))
  exact econgr (P := trace p x) fun u hu => congrArg Complex.im (assembled_eq p f ((trace_le hu).trans hx))

variable {T V : Finset Bits} {w v : Bits → ℝ}

lemma evaluate_source (p : Parameter) (w : Bits → ℝ) (g : Bits → ℝ) (ht : T ⊆ words 2 n) :
    evaluate p T w (assembled p n fun x => (g x : ℂ)) = ↑(∑ x ∈ T, w x * g x) := by
  simp only [evaluate,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro x hx
  rw [read_assembled _ _ ((mem_words x n).mp (ht hx)).le]

lemma transfer (h : Plan p n R M S) (ht : T ⊆ words 2 n) (hv : V ⊆ words 2 n)
    (hE : 0 ≤ E) (hd : ∀ q ∈ queries n (R*M),
      |(∑ x ∈ T, w x * moments p q x) - ∑ x ∈ V, v x * moments p q x| ≤ E)
    {g : Bits → ℝ} (hg : State 0 (angular S/M) (R*M) (fun x => (g x:ℂ))) :
    |(∑ x ∈ T, w x * g x) - ∑ x ∈ V, v x * g x| ≤ (n+1:ℝ)*(exp (expense M S)*E) := by
  let D := evaluate p T w - evaluate p V v
  have he (q : Query) (hq : q ∈ queries n (R*M)) : ‖D (indicator q)‖ ≤ E := by
    unfold D
    rw [LinearMap.sub_apply,evaluate_query,evaluate_query,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hd q hq
  have hc : (capacity S^M)^(R*M) ≤ exp (expense M S) := by
    rw [pow_mul,expense,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold AverageTrace.capacity; positivity) h.rank_budget _
  have hh := assembled_bound hg (h.room_many (le_refl n)) hE he
  unfold D at hh
  rw [LinearMap.sub_apply,evaluate_source _ _ g ht,evaluate_source _ _ g hv,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh.trans (by gcongr)

end

end TruthMines.Results.PopulationTrace
