module

public import TruthMines.Results.RoundAverage.Root

/-!
# The price of cutting through a specified interval
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

def index (hn : 0 < n) := push (fair (Fin n) (by simpa using hn)) Fin.val

lemma index_sum (hn : 0 < n) (F : ℕ → ℝ) :
    (index hn).E F = (n:ℝ)⁻¹ * ∑ i ∈ range n, F i := by
  rw [index,eval_push,← Fin.sum_univ_eq_sum_range F n,mul_sum]
  simp only [fair,law,Fintype.card_fin]

lemma average_error {F : ℕ → ℝ} (hn : 0 < n) (hR : R ≤ n) (hE : 0 ≤ E)
    (hf : ∀ i, |F i| ≤ 2) (hh : ∀ i < n, R ≤ i → |F i| ≤ E) :
    |(index hn).E F| ≤ E + 2*R/n := by
  have hu : ∑ i ∈ range n, |F i| ≤ (n:ℝ)*E + 2*R := by
    calc
      _ ≤ ∑ i ∈ range n, (E + if i < R then 2 else 0) := by
        refine sum_le_sum fun i hi => ?_
        split
        · linarith [hf i]
        next hj => simpa using hh i (mem_range.mp hi) (by omega)
      _ = _ := by
        have hr : (range n).filter (· < R) = range R := by
          ext i
          simp only [mem_filter,mem_range]
          omega
        rw [sum_add_distrib,← sum_filter,hr,sum_const,sum_const,card_range,card_range,
          nsmul_eq_mul,nsmul_eq_mul,mul_comm (R:ℝ)]
  rw [index_sum,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hu)
    (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq ?_
  field_simp

lemma rotate_away (hi : i ≤ (U ++ V).length) (hu : U.length ≤ i) :
    ∃ a b : Bits, (U ++ V).rotate i = a ++ (U ++ b) := by
  refine ⟨(U++V).drop i,V.take (i-U.length),?_⟩
  rw [List.rotate_eq_drop_append_take hi,List.take_append, List.take_of_length_le hu]

lemma mean_away (hn : 0 < n) (hx : x.length = n) (h : x = U ++ V)
    (hf : bounded f) (hX : |X| ≤ 1) (hE : 0 ≤ E)
    (hh : ∀ a b : Bits, List.IsRotated x (a ++ (U ++ b)) →
      |(trace p (a ++ (U ++ b))).E f - X| ≤ E) :
    |(randomRead p x).E f - X| ≤ E + 2*U.length/n := by
  rw [randomRead,Experiment.bind_eval,spin_sum hx hn,← index_sum hn]
  conv_lhs => arg 1; rhs; rw [← (index hn).const X]
  rw [← Experiment.sub]
  subst x
  have hu : U.length ≤ n := by simp only [List.length_append] at hx; omega
  refine average_error hn hu hE (fun i => (abs_sub _ _).trans ?_) ?_
  · have hb : |(trace p ((U++V).rotate i)).E f| ≤ 1 := abs_mean _ fun _ _ => hf _
    linarith
  intro i hi hu'
  obtain ⟨a,b,he⟩ := rotate_away (hi.le.trans hx.ge) hu'
  rw [he]
  exact hh a b ⟨i,he⟩

end

end TruthMines.Results.RoundAverage
