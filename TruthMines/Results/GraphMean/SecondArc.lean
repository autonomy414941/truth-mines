module

public import TruthMines.Results.GraphMean.Edges
public import TruthMines.Results.GraphMean.Leading

/-!
# The first discrepancy and the second arc estimate
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def discrepancy (G F : Graph n) (i j : ℕ) : ℂ :=
  (bit (G.edge i j):ℂ) - (bit (F.edge i j):ℂ)

lemma discrepancy_bound (G F : Graph n) (i j : ℕ) : ‖discrepancy G F i j‖ ≤ 1 := by
  unfold discrepancy bit
  cases G.edge i j <;> cases F.edge i j <;> simp

lemma first_diff (hne : G ≠ F) :
    ∃ i < n, (∀ a < i, ∀ b, discrepancy G F a b = 0) ∧
      ∃ j < n, (∀ b < j, discrepancy G F i b = 0) ∧ ‖discrepancy G F i j‖ = 1 := by
  classical
  have hh : ∃ a, ∃ b, G.edge a b ≠ F.edge a b := by
    by_contra! h
    exact hne (Graph.ext (funext fun i => funext (h i)))
  let i := Nat.find hh
  have hu : ∃ b, G.edge i b ≠ F.edge i b := Nat.find_spec hh
  let j := Nat.find hu
  have he : G.edge i j ≠ F.edge i j := Nat.find_spec hu
  have hl : i+j+1 < n := by
    by_contra! hx
    exact he ((G.outside i j hx).trans (F.outside i j hx).symm)
  refine ⟨i,by omega,?_,j,by omega,?_,?_⟩
  · intro a ha b
    have hg : G.edge a b = F.edge a b := of_not_not fun h => Nat.find_min hh ha ⟨b,h⟩
    simp [discrepancy,hg]
  · intro b hb
    have hg : G.edge i b = F.edge i b := of_not_not (Nat.find_min hu hb)
    simp [discrepancy,hg]
  unfold discrepancy bit
  generalize G.edge i j = b at *
  generalize F.edge i j = c at *
  cases b <;> cases c <;> simp_all

def slice (G F : Graph n) (v : ℂ) (i : ℕ) :=
  ∑ j ∈ range n, v^j * discrepancy G F i j

lemma slice_bound (G F : Graph n) (hv : ‖v‖ ≤ 1) (i : ℕ) : ‖slice G F v i‖ ≤ n := by
  unfold slice
  rw [← mul_one (n:ℝ)]
  apply sum_norm_range
  intro j _
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
    (discrepancy_bound G F i j)

lemma expand_slice (G F : Graph n) (z v : ℂ) :
    surface G z v 1 - surface F z v 1 = ∑ i ∈ range n, z^i * slice G F v i := by
  simp only [surface,one_pow,mul_one,slice,← sum_sub_distrib,mul_sum,discrepancy]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma two_arcs (h : Window n s) (hne : G ≠ F) :
    ∃ z v : ℂ, ‖z‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖1-z‖ ≤ 5/(s:ℝ) ∧ ‖1-v‖ ≤ 5/(s:ℝ) ∧
      exp (-(4*10^8*(s:ℝ)^2)) ≤ ‖surface G z v 1 - surface F z v 1‖ := by
  obtain ⟨i,hi,h₀,j,hj,h₁,h₂⟩ := first_diff hne
  obtain ⟨v,hv,ht,hu⟩ := leading_arc h hj (discrepancy_bound G F i) h₁ h₂
  obtain ⟨Q,hQ⟩ := series_polynomial n i (slice G F v) 1
  have hm (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ exp (10^6*(s:ℝ)) := by
    rw [hQ,one_mul]
    refine (series_le (by positivity : 0 ≤ (n:ℝ)) (fun k _ _ => slice_bound G F hv k)
      hz.le).trans ?_
    rw [← sq]
    exact h.square_le.trans (exp_le_exp.mpr (by linarith [h.one]))
  have he : exp (-(10^6*(s:ℝ))) ≤ ‖Q.eval 0‖ := by
    rw [hQ,mul_zero,series_zero hi]
    exact hu
  have hs := h.pos
  have ha : 1/(s:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact h.one
  obtain ⟨z,hz,hb,hc⟩ := arc_base (by positivity) ha (by linarith [h.one]) Q hm he
  refine ⟨z,v,hz.le,hv,by rwa [← mul_div_assoc,mul_one] at hb,ht,?_⟩
  have hd : ∀ a < i, slice G F v a = 0 := by
    intro a ha
    simp [slice,h₀ a ha]
  rw [expand_slice,series_expand hi.le hd,norm_mul,norm_pow,hz,one_pow,one_mul]
  rw [hQ,one_mul,div_div_eq_mul_div,div_one] at hc
  convert hc using 2
  ring

end

end TruthMines.Results.GraphMean
