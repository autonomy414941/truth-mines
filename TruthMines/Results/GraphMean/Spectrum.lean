module

public import TruthMines.Results.GraphMean.Transfer
public import TruthMines.Results.AverageTrace.Orthogonal

/-!
# Reading off the mean data from the coefficients
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def evaluate (n : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range n, f i*z^i

lemma transform_poly (p : Parameter) (G : Graph n) (z v : ℂ) :
    transform p G z v 1 =
      ∑ i ∈ range n, ∑ j ∈ range n, (mean p G i j:ℂ)*z^i*v^j := by
  unfold transform mean
  trans cm (survivors p n) (fun x =>
    ∑ i ∈ range n, ∑ j ∈ range n, (entry G x i j:ℂ)*z^i*v^j)
  · apply cm_congr
    intro x hx
    simp [edge_expansion G z v 1 (survive_length hx)]
  simp_rw [cm_sum,cm_mul',cm_real]

lemma transform_joint (hn : 0 < n) (p : Parameter) (G : Graph n) (z v w : ℂ) :
    transform p G z v w = evaluate n (fun i =>
      evaluate n (fun j => evaluate n (fun t => (byLength p G i j t:ℂ)) w) v) z := by
  unfold transform evaluate byLength
  simp_rw [← cm_real,← cm_mul',← cm_sum,← cm_mul',← cm_sum,← cm_mul',← cm_sum]
  apply cm_congr
  intro x hx
  rw [edge_expansion G z v w (survive_length hx)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hh : x.length-(i+j+2) < n := by have := survive_length hx; omega
  simp [apply_ite Complex.ofReal,ite_mul,hh]
  ring

lemma fourier (hi : i < n) (f : ℕ → ℂ) (hw : IsPrimitiveRoot z n) :
    (∑ k ∈ range n, evaluate n f (z^k)*conj (z^k)^i)/(n:ℂ) = f i := by
  unfold evaluate
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm,sum_div]
  have aux (j : ℕ) (hj : j ∈ range n) :
      (∑ k ∈ range n, f j*((z^k)^j*conj (z^k)^i))/(n:ℂ) =
        if i=j then f j else 0 := by
    rw [← mul_sum,mul_div_assoc,orthogonality hw (mem_range.mp hj) hi]
    split <;> simp
  rw [sum_congr rfl aux]
  simp [hi]

lemma coeff_le (hi : i < n) (f : ℕ → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖evaluate n f z‖ ≤ B) : ‖f i‖ ≤ B := by
  have hn : n ≠ 0 := by omega
  have hw := Complex.isPrimitiveRoot_exp n hn
  have hz := hw.norm'_eq_one hn
  rw [← fourier hi f hw,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _ ∈ range n, B
  · refine sum_le_sum fun k _ => ?_
    rw [norm_mul,norm_pow,Complex.norm_conj,norm_pow,hz,one_pow,one_pow,mul_one]
    exact h _ (by rw [norm_pow,hz,one_pow])
  simp [mul_comm]

lemma evaluate_sub (n : ℕ) (f g : ℕ → ℂ) (z : ℂ) :
    evaluate n (fun i => f i - g i) z = evaluate n f z - evaluate n g z := by
  simp only [evaluate,sub_mul,sum_sub_distrib]

lemma joint_bound (hn : 0 < n)
    (h : ∀ z v w : ℂ, ‖z‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
      ‖transform p G z v w - transform p F z v w‖ ≤ B) :
    jointDistance n (byLength p G) (byLength p F) ≤ (n:ℝ)^3 * B := by
  trans ∑ _ ∈ range n, ∑ _ ∈ range n, ∑ _ ∈ range n, B
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun t ht => ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
    apply coeff_le (mem_range.mp ht) (fun u =>
      (byLength p G i j u:ℂ) - (byLength p F i j u:ℂ))
    intro w hw
    apply coeff_le (mem_range.mp hj) (fun k => evaluate n
      (fun u => (byLength p G i k u:ℂ) - (byLength p F i k u:ℂ)) w)
    intro v hv
    apply coeff_le (mem_range.mp hi) (fun l => evaluate n (fun k => evaluate n
      (fun u => (byLength p G l k u:ℂ) - (byLength p F l k u:ℂ)) w) v)
    intro z hz
    simpa only [transform_joint hn,evaluate_sub] using h z v w hz hv hw
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end

end TruthMines.Results.GraphMean
