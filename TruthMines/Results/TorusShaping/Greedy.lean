module

public import TruthMines.Results.TorusShaping.Support

/-!
# Greedy uniform approximation by prime-period atoms

Apply the support bound to the signed exponential weights of all points.
This avoids both a separation theorem and a probability space for sampling.
The inductive invariant keeps the torus polynomial and the ordinary real
approximation error separate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Real MvPolynomial TruthMines.Results.TorusPolynomialBounds

variable {n q : ℕ} {h : Cube n → ℝ}

lemma Supported.bound (hs : Supported q h) (x : Cube n) : |h x| ≤ 1 := by
  have aux (c : ℝ) : ∃ f, Atom q f ∧ c * h x ≤ c * f x := by
    obtain ⟨f,hf,he⟩ := hs (fun y => if y = x then c else 0)
    refine ⟨f,hf,?_⟩
    simpa [ite_mul] using he
  obtain ⟨f,hf,hf'⟩ := aux 1
  obtain ⟨g,hg,hg'⟩ := aux (-1)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hg.1 x)).1],
    by linarith [(abs_le.mp (hf.1 x)).2]⟩

private def potential (η : ℝ) (S : Cube n → ℝ) :=
  ∑ x, (exp (η*S x) + exp (-(η*S x)))

private lemma exp_step {η u : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (hu : |u| ≤ 2) : exp (η*u) ≤ 1 + η*u + 4*η^2 := by
  have h : |η*u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hη]
    nlinarith
  have h₂ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  have hu' : u^2 ≤ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hh
    linarith
  linarith only [h₂, mul_le_mul_of_nonneg_left hu' (sq_nonneg η)]

private lemma potential_step {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (r u : ℝ) (hu : |u| ≤ 2) :
    exp (η*(r+u)) + exp (-(η*(r+u))) ≤
    exp (4*η^2) * (exp (η*r) + exp (-(η*r))) +
      η * ((exp (η*r) - exp (-(η*r))) * u) := by
  rw [mul_add, neg_add, exp_add, exp_add, ← mul_neg η u]
  have h₁ := mul_le_mul_of_nonneg_left (exp_step hη hsmall hu) (exp_pos (η*r)).le
  have h₂ := mul_le_mul_of_nonneg_left (exp_step hη hsmall (by simpa using hu : |-u| ≤ 2))
    (exp_pos (-(η*r))).le
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*η^2))
    (add_nonneg (exp_pos (η*r)).le (exp_pos (-(η*r))).le)
  linarith only [h₁,h₂,he]

private lemma select_step (hs : Supported q h) {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (S : Cube n → ℝ) : ∃ f, Atom q f ∧
      potential η (fun x => S x + (h x - f x)) ≤ exp (4*η^2) * potential η S := by
  let v := fun x => exp (η*S x) - exp (-(η*S x))
  obtain ⟨f,hf,hv⟩ := hs v
  refine ⟨f,hf,?_⟩
  have hsum : ∑ x, v x * (h x - f x) ≤ 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    exact sub_nonpos.mpr hv
  refine le_trans ?_ (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hη hsum))
  rw [potential, potential, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply potential_step hη hsmall
  exact (abs_sub _ _).trans ((add_le_add (hs.bound x) (hf.1 x)).trans (by norm_num))

private lemma start_bound (n : ℕ) (η : ℝ) :
    potential η (fun _ : Cube n => 0) ≤ exp ((n:ℝ)+1) := by
  have ht : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ = 2 ^ n * (2:ℝ) := by simp [potential, Cube]; ring
    _ ≤ exp 1 ^ n * exp 1 := by gcongr
    _ = _ := by rw [← exp_nat_mul, mul_one, exp_add]

private lemma potential_bound {η B : ℝ} (hη : 0 ≤ η) (S : Cube n → ℝ)
    (hB : potential η S ≤ exp B) (x : Cube n) : η * |S x| ≤ B := by
  apply Real.exp_le_exp.mp
  refine le_trans ?_ ((single_le_sum (s := (univ : Finset (Cube n)))
    (f := fun y => exp (η*S y) + exp (-(η*S y))) (by intros; positivity) (mem_univ x)).trans hB)
  rw [← show |η * S x| = η * |S x| by rw [abs_mul, abs_of_nonneg hη]]
  rcases le_total 0 (η*S x) with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (exp_pos _).le

lemma Approximable.add {f g : Cube n → ℝ} {d : ℕ} {ε δ : ℝ}
    (hf : Approximable f d ε) (hg : Approximable g d δ) :
    Approximable (fun x => f x + g x) d (ε+δ) := by
  obtain ⟨P,hP,h₁⟩ := hf
  obtain ⟨Q,hQ,h₂⟩ := hg
  refine ⟨P+Q,(totalDegree_add _ _).trans (max_le hP hQ),?_⟩
  intro x
  obtain ⟨i,hi⟩ := h₁ x
  obtain ⟨j,hj⟩ := h₂ x
  refine ⟨i+j,?_⟩
  rw [map_add, Int.cast_add, show ∀ a b c d i j : ℝ,
    a+b-(c+d)-(i+j) = (a-c-i)+(b-d-j) by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add hi hj)

/-- The residual is the desired sum minus the sum of selected atoms.
The scalar c is built into the table rounding at every step. -/
theorem Supported.greedy (hs : Supported q h) (hq : 0 < q)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (l m : ℕ) (c : ℝ) :
    ∃ S : Cube n → ℝ, (∀ x, η * |S x| ≤ (n:ℝ)+1 + m*(4*η^2)) ∧
      Approximable (fun x => c * (m * h x - S x)) (16*q*l^2) (m * (1 / (q:ℝ)^l)) := by
  have aux (j : ℕ) : ∃ S : Cube n → ℝ, potential η S ≤ exp ((n:ℝ)+1 + j*(4*η^2)) ∧
      Approximable (fun x => c * (j * h x - S x)) (16*q*l^2) (j * (1 / (q:ℝ)^l)) := by
    induction j with
    | zero =>
      refine ⟨fun _ => 0,by simpa using start_bound n η,0,by simp,?_⟩
      intro x
      exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨S,hS,happ⟩ := ih
      obtain ⟨f,hf,hsel⟩ := select_step hs hη hsmall S
      refine ⟨fun x => S x + (h x - f x),?_,?_⟩
      · refine hsel.trans ((mul_le_mul_of_nonneg_left hS (exp_pos _).le).trans_eq ?_)
        rw [← Real.exp_add, Nat.cast_succ]
        congr 1
        ring
      · have ha := happ.add (hf.approx hq l c)
        rw [Nat.cast_succ, add_mul _ _ (1 / (q:ℝ)^l), one_mul]
        convert ha using 1
        funext x
        ring
  obtain ⟨S,hS,happ⟩ := aux m
  exact ⟨S,potential_bound hη S hS,happ⟩


end TruthMines.Results.TorusShaping

end
