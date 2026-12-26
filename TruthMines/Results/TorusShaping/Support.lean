module

public import TruthMines.Results.TorusShaping.Rounding
public import TruthMines.Results.TorusShaping.Filter

/-!
# Linear functionals of the shaped profile

For any real weights on the whole cube an atom does at least as well
as the normalized lift. The atom may depend on the weights. This is
the only separation statement used in the greedy approximation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex TruthMines.Results.TorusPolynomialBounds

open scoped ComplexConjugate

variable {n q : ℕ}

/-- Each real linear functional is bounded by its value at some atom. -/
def Supported (q : ℕ) (h : Cube n → ℝ) : Prop :=
  ∀ v : Cube n → ℝ, ∃ f, Atom q f ∧ ∑ x, v x * h x ≤ ∑ x, v x * f x

lemma loss_power {Q H : ℝ} (hQ : 0 < Q) (hH : 0 < H) (hn : (n:ℝ) ≤ Q^3)
    (h : Q ≤ H * Real.log Q) :
    (1 + 10000 / (Q * (Q * H))) ^ n ≤ Q ^ 10000 := by
  let u := 10000 / (Q * (Q * H))
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ ≤ (Real.exp u)^n :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hu)
        (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp (n * u) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Q^3 * u) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hu)
    _ = Real.exp (10000 * (Q/H)) := by congr 1; unfold u; field_simp
    _ ≤ Real.exp (↑(10000:ℕ) * Real.log Q) := by
      push_cast
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mpr (by rwa [mul_comm])) (by norm_num)
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hQ]

private lemma uniform_atom (v : Cube n → ℝ) (X : ℕ → ℝ) (s : Finset ℕ)
    (D : ℝ) (hD : 0 ≤ D) (hp : (primes q).Nonempty)
    (h : ∀ j ∈ s, ∃ f, Atom q f ∧ 0 ≤ ∑ x, v x * f x ∧ X j ≤ D * ∑ x, v x * f x) :
    ∃ f, Atom q f ∧ 0 ≤ ∑ x, v x * f x ∧ ∀ j ∈ s, X j ≤ D * ∑ x, v x * f x := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
    exact ⟨fun _ => 0, ⟨by simp, p,h₁,h₂,h₃,fun _ => 0,fun _ => 0,fun _ => rfl⟩, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨f,hf,hf₀,hf'⟩ := h j (mem_insert_self _ _)
    obtain ⟨g,hg,hg₀,hg'⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rcases le_total (∑ x, v x * f x) (∑ x, v x * g x) with hfg|hgf
    · refine ⟨g,hg,hg₀,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact hf'.trans (mul_le_mul_of_nonneg_left hfg hD)
      · exact hg' i h'
    · refine ⟨f,hf,hf₀,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact hf'
      · exact (hg' i h').trans (mul_le_mul_of_nonneg_left hgf hD)

private lemma combine (s : Finset ℕ) (v : Cube n → ℝ) (z b : ℕ → ℂ)
    {T : ℝ} (h : ∀ j ∈ s, ‖∑ x, (v x:ℂ) * z j ^ hammingWeight x‖ ≤ T) :
    (∑ x, v x * (∑ j ∈ s, b j * z j ^ hammingWeight x).re) ≤
      (∑ j ∈ s, ‖b j‖) * T := by
  simp_rw [← Complex.re_ofReal_mul, mul_sum, Complex.re_sum]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro j hj
  rw [← Complex.re_sum]
  simp_rw [mul_left_comm (v _ : ℂ) (b j), ← mul_sum]
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _)

lemma n_add_one_bound {Q : ℝ} (hq : 2 ≤ Q) (hn : (n : ℝ) ≤ Q^3) :
    (n:ℝ) + 1 ≤ Q^4 := by
  have h₁ : 1 ≤ Q^3 := one_le_pow₀ (by linarith)
  rw [show (4:ℕ) = 3+1 by rfl, pow_succ]
  nlinarith

private lemma total_loss (hq : (2:ℝ) ≤ q) (hn : (n:ℝ) ≤ (q:ℝ)^3) :
    ((n:ℝ) + 1) * (q:ℝ)^33000 * (q:ℝ)^10000 ≤ (q:ℝ)^50000 := by
  calc
    _ ≤ (q:ℝ)^4 * (q:ℝ)^33000 * (q:ℝ)^10000 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (n_add_one_bound hq hn) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by decide)

/-- Every profile has a lift close to a positive scalar times a supported function. -/
theorem supported_lift (hq : 16 ≤ q) (hh : 132 ≤ (primes q).card)
    (hlog : (q:ℝ) ≤ (primes q).card * Real.log q) (hn : n ≤ q^3) (F : ℕ → ℝ) :
    ∃ h : Cube n → ℝ, Supported q h ∧ ∀ x, ∃ r : ℤ,
      |(q:ℝ)^50000 * h x - F (hammingWeight x) - r| ≤ ((n:ℝ) + 1) * (2 / (q:ℝ)^16) := by
  obtain ⟨N,s,b,hgood,hmass,happrox⟩ := shaped hq hh n F
  let z := fun j => conj (pt N j)
  let g (x : Cube n) := (∑ j ∈ s, b j * z j ^ hammingWeight x).re
  have hq' : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (0:ℝ) < q := by linarith
  have hn' : (n:ℝ) ≤ (q:ℝ)^3 := by exact_mod_cast hn
  have hH : (132:ℝ) ≤ (primes q).card := by exact_mod_cast hh
  have hH' : (0:ℝ) < (primes q).card := by linarith
  have hB : 0 < (q:ℝ)^50000 := by positivity
  refine ⟨fun x => g x / (q:ℝ)^50000,?_,?_⟩
  · intro v
    let X (j : ℕ) := ‖∑ x, (v x:ℂ) * z j ^ hammingWeight x‖
    have hsingle (j : ℕ) (hj : j ∈ s) : ∃ f, Atom q f ∧ 0 ≤ ∑ x, v x * f x ∧
        X j ≤ (q:ℝ)^10000 * ∑ x, v x * f x := by
      obtain ⟨p,hp,a,ha⟩ := selected_prime (by omega) (by omega) (hgood j hj)
      have h₁ := round_one hq (mem_primes.mp hp).1 (by nlinarith)
        (by rw [norm_conj, norm_pt]) ha
      obtain ⟨f,hf,h₀,hform⟩ := round_atom hp (by positivity) h₁ v
      exact ⟨f,hf,h₀,hform.trans
        (mul_le_mul_of_nonneg_right (loss_power hQ hH' hn' hlog) h₀)⟩
    obtain ⟨f,hf,h₀,hf'⟩ := uniform_atom v X s ((q:ℝ)^10000) (by positivity)
      (card_pos.mp (by omega : 0 < (primes q).card)) hsingle
    refine ⟨f,hf,?_⟩
    simp_rw [← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ hB, mul_comm _ ((q:ℝ)^50000)]
    refine (combine s v z b hf').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans
        (total_loss (by linarith) hn')) h₀
  · intro x
    rw [mul_div_cancel₀ _ hB.ne']
    exact happrox _ ((card_le_univ (onesFinset x)).trans_eq (Fintype.card_fin n))


end TruthMines.Results.TorusShaping

end
