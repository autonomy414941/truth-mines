module

public import TruthMines.Results.RelativeLehmer.Product
public import TruthMines.Results.RelativeLehmer.Energy

/-!
# The local contribution at the split prime

Each off-diagonal block gives at least n(min(i,j)+1) log p,
where n is the relative degree. This cubic growth in the number
of layers pays for the archimedean diagonal.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Real Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

lemma pair_eq (σ : A →+* PadicAlgCl p.val) (hne : x ≠ y) :
    pair x y ⟨some p,σ⟩ = -log (chord (σ x) (σ y)) := by
  rw [pair,local_eq,local_eq]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (σ.injective.ne hne))
  change log (max 1 ‖σ x‖) + log (max 1 ‖σ y‖) - log ‖σ (x-y)‖ = _
  rw [map_sub,chord,log_div hn (by positivity),log_mul (by positivity) (by positivity)]
  ring

private lemma prime_row (hx : Nontorsion x) (hy : y ∈ conjugates p x)
    (σ : A →+* PadicAlgCl p.val) {i j : ℕ} (h : j < i) :
    (j+1:ℝ) * log p.val ≤
      ∑ z ∈ conjugates p x, pair (y^(p.val^i)) (z^(p.val^j)) ⟨some p,σ⟩ := by
  let d := fun z ↦ chord (σ (y^(p.val^i))) (σ (z^(p.val^j)))
  have hd (z) (hz : z ∈ conjugates p x) : 0 < d z :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (σ.injective.ne (layers_ne hx hy hz h.ne'))))
      (by positivity)
  have he (z) (hz : z ∈ conjugates p x) :
      pair (y^(p.val^i)) (z^(p.val^j)) ⟨some p,σ⟩ = -log (d z) :=
    pair_eq σ (layers_ne hx hy hz h.ne')
  have H := log_le_log (prod_pos hd) (row_product σ hy h.le)
  rw [log_pow,one_div,log_inv,Nat.cast_add,Nat.cast_one,mul_neg] at H
  rw [sum_congr rfl he,sum_neg_distrib,← log_prod fun z hz ↦ (hd z hz).ne']
  exact le_neg.mpr H

private lemma prime_lower (hx : Nontorsion x)
    (σ : A →+* PadicAlgCl p.val) {i j : ℕ} (h : j < i) :
    relativeDegree p x * ((j+1:ℝ) * log p.val) ≤ block p x i j ⟨some p,σ⟩ := by
  have H := sum_le_sum (s := conjugates p x) fun _ hy ↦ prime_row hx hy σ h
  rwa [sum_const,card_conjugates,nsmul_eq_mul] at H

lemma sum_succ (m : ℕ) :
    ∑ j ∈ range m, ((j:ℝ)+1) = m*(m+1:ℝ)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

theorem prime_total (hx : Nontorsion x) (σ : A →+* PadicAlgCl p.val) (m : ℕ) :
    relativeDegree p x * (m:ℝ) * (((m:ℝ)^2-1)/3 * log p.val) ≤
      total p x m ⟨some p,σ⟩ := by
  let v : Emb A := ⟨some p,σ⟩
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have H := sum_le_sum (s := range m) fun j hj ↦ prime_lower hx σ (mem_range.mp hj)
    rw [← mul_sum,← sum_mul,sum_succ] at H
    have H' : ∑ i ∈ range m, block p x i m v = ∑ i ∈ range m, block p x m i v :=
      sum_congr rfl fun _ _ ↦ block_symm ..
    have H0 := block_finite p x m m (v := v) (by simp [v])
    change _ ≤ total p x m v at ih
    change _ ≤ total p x _ v
    unfold total at ih ⊢
    rw [sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,H']
    push_cast
    dsimp [v] at *
    linarith

end TruthMines.Results.RelativeLehmer
