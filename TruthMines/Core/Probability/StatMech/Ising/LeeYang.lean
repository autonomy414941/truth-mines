module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Sym.Sym2

/-!
# The Lee–Yang theorem

Consider spins `σ i = ±1` on a finite set, with ferromagnetic pair interactions `J e ≥ 0` along the
edges `e` of a finite set and with complex magnetic fields.

* `lee_yang`: the partition function is not zero if all fields have a positive real part.
* `lee_yang_circle`: in a homogeneous field `h`, all zeros of the partition function are purely
  imaginary. In terms of the fugacity `exp (-2 h)`, they lie on the unit circle.
* `exists_sq_freePartition_eq`: so the square of the partition function `Z h` in a real field `h` is
  a product of factors `2 (cosh (2 h) - x)` with `|x| ≤ 1`, one for each site.
* `log_freePartition_add_log_freePartition_le`: for `h ≠ 0`, the second difference
  `log Z (h + t) + log Z (h - t) - 2 log Z h` is at most the number of sites times a function of `h`
  and `t`, which is of the order `t ^ 2`. This bound does not depend on the interaction.

The proof of the first theorem is by induction over the edges, with the method of Asano. Let the
variables `z i` be the fugacities of the spins `-1`. If the variables at two sites get the common
factor `t`, the partition function is a polynomial `A + S t + E t ^ 2`. By induction it has no zero
in the closed unit disc. The interaction `a` between the two sites changes its value at `t = 1` to
`A + a S + E`, which is not zero for `|a| ≤ 1` (`add_mul_add_ne_zero`).

References: T. D. Lee and C. N. Yang, *Statistical theory of equations of state and phase
transitions. II. Lattice gas and Ising model*, Phys. Rev. 87 (1952) 410–419; T. Asano, *Theorems on
the partition functions of the Heisenberg ferromagnets*, J. Phys. Soc. Japan 29 (1970) 350–359;
D. Ruelle, *Extension of the Lee–Yang circle theorem*, Phys. Rev. Lett. 26 (1971) 303–304.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset

/-! ## One edge -/

/-- **The step for one edge.** If a polynomial `A + S t + E t ^ 2` has no zero in the closed unit
disc, then `A + a S + E ≠ 0` for all real `a` with `|a| ≤ 1`. -/
theorem add_mul_add_ne_zero {A S E : ℂ} (h : ∀ t : ℂ, ‖t‖ ≤ 1 → A + S * t + E * t ^ 2 ≠ 0) {a : ℝ}
    (ha : |a| ≤ 1) : A + a * S + E ≠ 0 := by
  have hA : A ≠ 0 := by simpa using h 0 (by simp)
  -- `A + S t + E t ^ 2 = A (1 - x t) (1 - y t)`
  obtain ⟨x, hx⟩ : ∃ x : ℂ, A * (x * x) + S * x + E = 0 := by
    refine exists_quadratic_eq_zero hA ?_
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim A S E) two_pos
    exact ⟨s, by rw [← hs, sq]⟩
  obtain ⟨y, hy⟩ : ∃ y, S = -A * (x + y) := ⟨-S / A - x, by field_simp; ring⟩
  have hE : E = A * (x * y) := by
    rw [hy] at hx
    linear_combination hx
  have hfac (t : ℂ) : A + S * t + E * t ^ 2 = A * ((1 - x * t) * (1 - y * t)) := by
    rw [hy, hE]; ring
  have hlt {x y : ℂ} (hfac : ∀ t : ℂ, A + S * t + E * t ^ 2 = A * ((1 - x * t) * (1 - y * t))) :
      ‖x‖ < 1 := by
    by_contra! hx
    have hx₀ : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hx)
    refine h x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx) ?_
    rw [hfac, mul_inv_cancel₀ hx₀]
    ring
  have hx₁ : ‖x‖ < 1 := hlt hfac
  have hy₁ : ‖y‖ < 1 := hlt (x := y) (y := x) fun t ↦ by rw [hfac, mul_comm (1 - x * t)]
  intro h₀
  have h₁ : x * (y - a) = a * y - 1 := by
    have h₂ : A * (1 - a * (x + y) + x * y) = 0 := by
      rw [← h₀, hy, hE]; ring
    linear_combination (mul_eq_zero.1 h₂).resolve_left hA
  -- the Möbius transformation with the real coefficient `a`
  have h₂ : ‖a * y - 1‖ ^ 2 - ‖y - a‖ ^ 2 = (1 - a ^ 2) * (1 - ‖y‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have ha₂ : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
  have hy₂ : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg y) hy₁ two_ne_zero
  have h₃ : ‖y - a‖ ≤ ‖a * y - 1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith
  rw [← h₁, norm_mul] at h₃
  have h₄ : ‖y - a‖ = 0 := by
    by_contra h₄
    have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₄)
    nlinarith
  have h₅ : y = a := sub_eq_zero.1 (norm_eq_zero.1 h₄)
  rw [h₅, sub_self, mul_zero] at h₁
  have h₆ : a * a = 1 := by exact_mod_cast (sub_eq_zero.1 h₁.symm)
  rw [h₅, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hy₂
  nlinarith

/-! ## The theorem -/

/-- The spin `true` has the value `1`, and `false` has the value `-1`. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The interaction of the spins along the edges in `s`: the product of `a e` over the edges `e` in
`s` whose endpoints have different spins. -/
noncomputable def edgeWeight (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∏ e ∈ s, if (e.map σ).IsDiag then 1 else a e

variable [DecidableEq ι]

/-- **The Lee–Yang theorem** for the partition function as a polynomial with a variable `z i` for
every site, which is the fugacity of the spin `-1`: it has no zeros with `|z i| < 1` for all `i`. -/
theorem sum_edgeWeight_mul_prod_ne_zero (s : Finset (Sym2 ι)) {a : Sym2 ι → ℝ}
    (ha : ∀ e ∈ s, |a e| ≤ 1) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    ∑ σ : ι → Bool, (edgeWeight s a σ : ℂ) * ∏ i, (if σ i then 1 else z i) ≠ 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    have h₁ : ∑ σ : ι → Bool, (edgeWeight ∅ a σ : ℂ) * ∏ i, (if σ i then 1 else z i) =
        ∏ i, (1 + z i) := by
      simp only [edgeWeight, prod_empty, Complex.ofReal_one, one_mul]
      rw [← Fintype.prod_sum fun i (b : Bool) ↦ if b then 1 else z i]
      simp
    rw [h₁, prod_ne_zero_iff]
    intro i _ h
    have := hz i
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h, norm_one] at this
    exact lt_irrefl _ this
  | insert e s he ih =>
    have ih := fun {z} ↦ ih (fun e he ↦ ha e (mem_insert_of_mem he)) (z := z)
    have ha := ha e (mem_insert_self e s)
    induction e with | _ i j
    set W : (ι → Bool) → ℂ := fun σ ↦ edgeWeight s a σ * ∏ k, (if σ k then 1 else z k) with hW
    have hins (σ : ι → Bool) : (edgeWeight (insert s(i, j) s) a σ : ℂ) *
        ∏ k, (if σ k then 1 else z k) = W σ * if σ i = σ j then 1 else (a s(i, j) : ℂ) := by
      rw [edgeWeight, prod_insert he, ← edgeWeight]
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, hW]
      split_ifs <;> push_cast <;> ring
    simp only [hins]
    by_cases hij : i = j
    · simpa [hij, hW] using ih hz
    -- the sum over the configurations with given spins at `i` and `j`
    set Q : Bool → Bool → ℂ := fun b c ↦ ∑ σ, if σ i = b ∧ σ j = c then W σ else 0 with hQ
    have hsum (φ : Bool → Bool → ℂ) : ∑ σ, W σ * φ (σ i) (σ j) = Q true true * φ true true +
        Q true false * φ true false + Q false true * φ false true +
          Q false false * φ false false := by
      simp only [hQ, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      cases σ i <;> cases σ j <;> simp
    have key (t : ℂ) (ht : ‖t‖ ≤ 1) :
        Q true true + (Q true false + Q false true) * t + Q false false * t ^ 2 ≠ 0 := by
      have h₁ := ih (z := fun k ↦ (if k = i ∨ k = j then t else 1) * z k) fun k ↦ by
        rw [norm_mul]
        split_ifs
        · exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (hz k)
        · simpa using hz k
      have h₂ (σ : ι → Bool) : (edgeWeight s a σ : ℂ) *
          ∏ k, (if σ k then 1 else (if k = i ∨ k = j then t else 1) * z k) =
          W σ * ((if σ i then 1 else t) * if σ j then 1 else t) := by
        have h₃ (k : ι) : (if σ k then 1 else (if k = i ∨ k = j then t else 1) * z k) =
            (if σ k then 1 else z k) * ((if k = i then (if σ i then 1 else t) else 1) *
              if k = j then (if σ j then 1 else t) else 1) := by
          by_cases hi : k = i
          · subst hi
            simp only [hij, true_or, ite_true, ite_false, mul_one]
            split_ifs <;> ring
          · by_cases hj : k = j
            · subst hj
              simp only [hi, or_true, ite_true, ite_false, one_mul]
              split_ifs <;> ring
            · simp [hi, hj]
        simp only [h₃, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, hW]
        ring
      simp only [h₂] at h₁
      rw [hsum fun b c ↦ (if b then 1 else t) * if c then 1 else t] at h₁
      convert h₁ using 1
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    have h₁ := add_mul_add_ne_zero key ha
    rw [hsum fun b c ↦ if b = c then 1 else (a s(i, j) : ℂ)]
    convert h₁ using 1
    simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem edgeWeight_not (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (σ : ι → Bool) :
    edgeWeight s a (fun i ↦ !σ i) = edgeWeight s a σ := by
  refine prod_congr rfl fun e _ ↦ ?_
  induction e with | _ i j
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem edgeWeight_const (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (b : Bool) :
    edgeWeight s a (fun _ ↦ b) = 1 := by
  refine prod_eq_one fun e _ ↦ ?_
  induction e with | _ i j
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem edgeWeight_nonneg {s : Finset (Sym2 ι)} {a : Sym2 ι → ℝ} (ha : ∀ e ∈ s, 0 ≤ a e)
    (σ : ι → Bool) : 0 ≤ edgeWeight s a σ :=
  prod_nonneg fun e he ↦ by split_ifs <;> simp [ha e he]

/-- The sum over all configurations does not change if all spins are reversed. -/
theorem sum_not {M : Type*} [AddCommMonoid M] (F : (ι → Bool) → M) :
    ∑ σ : ι → Bool, F (fun i ↦ !σ i) = ∑ σ, F σ :=
  Equiv.sum_comp (Function.Involutive.toPerm (fun (σ : ι → Bool) i ↦ !σ i) fun σ ↦ by simp) F

omit [Fintype ι] [DecidableEq ι] in
/-- The Boltzmann factor of the pair interactions `J` in terms of the pairs of different spins. -/
theorem exp_sum_mul_isingSpin (s : Finset (Sym2 ι)) (J : Sym2 ι → ℝ) (σ : ι → Bool) :
    Real.exp (∑ e ∈ s, J e * (e.map fun i ↦ isingSpin (σ i)).mul) =
      Real.exp (∑ e ∈ s, J e) * edgeWeight s (fun e ↦ Real.exp (-2 * J e)) σ := by
  rw [edgeWeight, Real.exp_sum, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  induction e with | _ i j
  simp only [Sym2.map_mk, Sym2.mul_mk, Sym2.mk_isDiag_iff]
  cases σ i <;> cases σ j <;> simp [isingSpin, ← Real.exp_add] <;> ring_nf

/-- **The Lee–Yang theorem.** Consider spins `σ i = ±1` with the ferromagnetic pair interactions
`J e ≥ 0` for the edges `e` in `s`, and with a complex magnetic field `h i` at every site. If all
`h i` have a positive real part, the partition function is not zero. -/
theorem lee_yang (s : Finset (Sym2 ι)) {J : Sym2 ι → ℝ} (hJ : ∀ e ∈ s, 0 ≤ J e) {h : ι → ℂ}
    (hh : ∀ i, 0 < (h i).re) :
    ∑ σ : ι → Bool, Complex.exp (∑ e ∈ s, (J e * (e.map fun i ↦ isingSpin (σ i)).mul : ℝ) +
      ∑ i, h i * isingSpin (σ i)) ≠ 0 := by
  have h₁ (σ : ι → Bool) : Complex.exp (∑ e ∈ s, (J e * (e.map fun i ↦ isingSpin (σ i)).mul : ℝ) +
      ∑ i, h i * isingSpin (σ i)) = Complex.exp (∑ e ∈ s, (J e : ℂ) + ∑ i, h i) *
        ((edgeWeight s (fun e ↦ Real.exp (-2 * J e)) σ : ℂ) *
          ∏ i, (if σ i then 1 else Complex.exp (-2 * h i))) := by
    rw [Complex.exp_add, Complex.exp_add, mul_mul_mul_comm]
    congr 1
    · exact_mod_cast congrArg Complex.ofReal (exp_sum_mul_isingSpin s J σ)
    · rw [Complex.exp_sum, Complex.exp_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      cases σ i <;> simp [isingSpin, ← Complex.exp_add]
      ring_nf
  simp only [h₁, ← mul_sum]
  refine mul_ne_zero (Complex.exp_ne_zero _) (sum_edgeWeight_mul_prod_ne_zero s (fun e he ↦ ?_)
    fun i ↦ ?_)
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hJ e he]
  · rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have := hh i
    simp
    linarith

/-- **The circle theorem of Lee and Yang.** All zeros of the partition function in a homogeneous
complex magnetic field `h` are purely imaginary. In terms of the fugacity `exp (-2 h)`, they lie on
the unit circle. -/
theorem lee_yang_circle (s : Finset (Sym2 ι)) {J : Sym2 ι → ℝ} (hJ : ∀ e ∈ s, 0 ≤ J e) {h : ℂ}
    (h₀ : ∑ σ : ι → Bool, Complex.exp (∑ e ∈ s, (J e * (e.map fun i ↦ isingSpin (σ i)).mul : ℝ) +
      h * ∑ i, isingSpin (σ i)) = 0) : h.re = 0 := by
  rcases lt_trichotomy h.re 0 with hh | hh | hh
  · refine absurd ?_ (lee_yang s hJ (h := fun _ ↦ -h) fun _ ↦ by simpa using hh)
    rw [← h₀, ← sum_not]
    refine sum_congr rfl fun σ _ ↦ ?_
    have hs (b : Bool) : isingSpin (!b) = -isingSpin b := by cases b <;> simp [isingSpin]
    congr 2
    · refine congrArg _ (sum_congr rfl fun e _ ↦ ?_)
      induction e with | _ i j
      simp [hs]
    · simp [hs, mul_sum]
  · exact hh
  · refine absurd ?_ (lee_yang s hJ (h := fun _ ↦ h) fun _ ↦ hh)
    rw [← h₀]
    simp only [Complex.ofReal_sum, mul_sum]

/-! ## The zeros in terms of the fugacity -/

open Polynomial in
/-- The partition function as a polynomial in the fugacity of the spins `-1`. -/
noncomputable def leeYangPolynomial (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) : ℂ[X] :=
  ∑ σ : ι → Bool, C (edgeWeight s a σ : ℂ) * X ^ #{i | σ i = false}

theorem eval_leeYangPolynomial (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (z : ℂ) :
    (leeYangPolynomial s a).eval z =
      ∑ σ : ι → Bool, (edgeWeight s a σ : ℂ) * ∏ i, (if σ i then 1 else z) := by
  rw [leeYangPolynomial, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prod_ite, prod_const_one, prod_const, one_mul]
  simp

theorem monic_leeYangPolynomial (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) :
    (leeYangPolynomial s a).Monic ∧ (leeYangPolynomial s a).natDegree = Fintype.card ι := by
  have hle (σ : ι → Bool) : #{i | σ i = false} ≤ Fintype.card ι := card_le_univ _
  have h₁ : (leeYangPolynomial s a).natDegree ≤ Fintype.card ι :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hle σ)
  have h₂ : (leeYangPolynomial s a).coeff (Fintype.card ι) = 1 := by
    rw [leeYangPolynomial, Polynomial.finsetSum_coeff, sum_eq_single fun _ ↦ false]
    · simp [edgeWeight_const]
    · intro σ _ hσ
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro h
      refine hσ (funext fun i ↦ ?_)
      have := (card_eq_iff_eq_univ _).1 h.symm
      exact (mem_filter.1 (this.symm ▸ mem_univ i : i ∈ ({i | σ i = false} : Finset ι))).2
    · simp
  have h₃ : (leeYangPolynomial s a).natDegree = Fintype.card ι :=
    h₁.antisymm (Polynomial.le_natDegree_of_ne_zero (by rw [h₂]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, h₃, h₂], h₃⟩

/-- All zeros of the partition function, as a polynomial in the fugacity, lie on the unit circle. -/
theorem norm_eq_one_of_mem_roots {s : Finset (Sym2 ι)} {a : Sym2 ι → ℝ} (ha : ∀ e ∈ s, |a e| ≤ 1)
    {z : ℂ} (hz : z ∈ (leeYangPolynomial s a).roots) : ‖z‖ = 1 := by
  have h₀ := (Polynomial.mem_roots'.1 hz).2
  rw [Polynomial.IsRoot, eval_leeYangPolynomial] at h₀
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact absurd h₀ (sum_edgeWeight_mul_prod_ne_zero s ha fun _ ↦ h)
  · exact h
  · have hz₀ : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
    refine absurd ?_ (sum_edgeWeight_mul_prod_ne_zero s ha (z := fun _ ↦ z⁻¹) fun _ ↦ by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    have h₁ (σ : ι → Bool) : ∏ i, (if (!σ i) = true then 1 else z⁻¹) =
        z⁻¹ ^ Fintype.card ι * ∏ i, (if σ i then 1 else z) := by
      rw [← card_univ, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      cases σ i <;> simp [hz₀]
    rw [← sum_not]
    simp only [h₁, edgeWeight_not, mul_left_comm _ (z⁻¹ ^ _), ← mul_sum, h₀, mul_zero]

/-! ## The partition function in a homogeneous field -/

/-- The partition function in a homogeneous real magnetic field `h`. -/
noncomputable def freePartition (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (h : ℝ) : ℝ :=
  ∑ σ : ι → Bool, edgeWeight s a σ * Real.exp (h * ∑ i, isingSpin (σ i))

theorem freePartition_pos {s : Finset (Sym2 ι)} {a : Sym2 ι → ℝ} (ha : ∀ e ∈ s, 0 ≤ a e) (h : ℝ) :
    0 < freePartition s a h :=
  sum_pos' (fun σ _ ↦ mul_nonneg (edgeWeight_nonneg ha σ) (Real.exp_pos _).le)
    ⟨fun _ ↦ true, mem_univ _, by rw [edgeWeight_const, one_mul]; exact Real.exp_pos _⟩

theorem freePartition_eq (s : Finset (Sym2 ι)) (a : Sym2 ι → ℝ) (h : ℝ) :
    (freePartition s a h : ℂ) = Complex.exp (Fintype.card ι * h) *
      (leeYangPolynomial s a).eval (Complex.exp (-2 * h)) := by
  rw [freePartition, eval_leeYangPolynomial, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [mul_left_comm, Complex.ofReal_mul, ← card_univ, ← nsmul_eq_mul, Complex.exp_nsmul,
    ← prod_const, ← prod_mul_distrib, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sum,
    mul_sum, Complex.exp_sum]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  cases σ i <;> simp [isingSpin, ← Complex.exp_add]
  ring_nf

/-- **The partition function as a product over its zeros.** The numbers `x` are the real parts of
the zeros on the unit circle. -/
theorem exists_sq_freePartition_eq {s : Finset (Sym2 ι)} {a : Sym2 ι → ℝ}
    (ha : ∀ e ∈ s, |a e| ≤ 1) : ∃ c : Multiset ℝ, c.card = Fintype.card ι ∧ (∀ x ∈ c, |x| ≤ 1) ∧
      ∀ h, freePartition s a h ^ 2 = (c.map fun x ↦ 2 * (Real.cosh (2 * h) - x)).prod := by
  obtain ⟨hm, hd⟩ := monic_leeYangPolynomial s a
  have hcard : (leeYangPolynomial s a).roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hd]
  refine ⟨(leeYangPolynomial s a).roots.map Complex.re, by rw [Multiset.card_map, hcard],
    fun x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact (Complex.abs_re_le_norm z).trans (norm_eq_one_of_mem_roots ha hz).le
  · have h₁ (z : ℂ) : (leeYangPolynomial s a).eval z =
        ((leeYangPolynomial s a).roots.map fun r ↦ z - r).prod := by
      conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hm]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, freePartition_eq, h₁, Multiset.map_map,
      ← hcard]
    have h₃ : ∀ z ∈ (leeYangPolynomial s a).roots, ‖z‖ = 1 := fun z hz ↦
      norm_eq_one_of_mem_roots ha hz
    generalize (leeYangPolynomial s a).roots = R at h₃
    induction R using Multiset.induction_on with
    | empty => simp
    | cons z R ih =>
      have ih := ih fun z hz ↦ h₃ z (Multiset.mem_cons_of_mem hz)
      have hz := h₃ z (Multiset.mem_cons_self z R)
      -- the factor of one zero
      have h₄ : (Real.exp h * ‖(Real.exp (-2 * h) : ℂ) - z‖) ^ 2 =
          2 * (Real.cosh (2 * h) - z.re) := by
        have h₅ : ‖(Real.exp (-2 * h) : ℂ) - z‖ ^ 2 =
            Real.exp (-2 * h) ^ 2 - 2 * Real.exp (-2 * h) * z.re + 1 := by
          have h₆ : z.re * z.re + z.im * z.im = 1 := by
            rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linear_combination h₆
        have h₇ : Real.exp h ^ 2 * Real.exp (-2 * h) = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
        have h₈ : Real.exp h ^ 2 = Real.exp (2 * h) := by
          rw [← Real.exp_nat_mul]; simp
        rw [mul_pow, h₅, Real.cosh_eq, ← h₈, ← neg_mul]
        linear_combination (Real.exp (-2 * h) - 2 * z.re) * h₇
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← ih,
        Multiset.card_cons, Function.comp_apply, ← h₄]
      simp only [norm_mul, Complex.norm_exp]
      push_cast
      simp only [add_mul, one_mul, Complex.add_re, Complex.ofReal_re, Real.exp_add]
      ring

/-! ## The second difference of the logarithm -/

/-- A bound per site for the second difference in the field `h` of the logarithm of the partition
function. For `h ≠ 0` it is of the order `t ^ 2`. -/
noncomputable def secondDifferenceBound (h t : ℝ) : ℝ :=
  (Real.sinh (2 * t) ^ 2 + 2 * Real.cosh (2 * h) * (Real.cosh (2 * t) - 1)) /
    (2 * (Real.cosh (2 * h) - 1) ^ 2)

theorem secondDifferenceBound_nonneg (h t : ℝ) : 0 ≤ secondDifferenceBound h t := by
  have h₁ := Real.one_le_cosh (2 * t)
  have h₂ := Real.cosh_pos (2 * h)
  have h₃ : 0 ≤ Real.cosh (2 * t) - 1 := by linarith
  unfold secondDifferenceBound
  positivity

theorem tendsto_secondDifferenceBound_div (h : ℝ) :
    Filter.Tendsto (fun t ↦ secondDifferenceBound h t / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have h₂ : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h₃ : HasDerivAt (secondDifferenceBound h) 0 0 := by
    have h₄ := ((h₂.sinh.pow 2).add ((h₂.cosh.sub_const 1).const_mul
      (2 * Real.cosh (2 * h)))).div_const (2 * (Real.cosh (2 * h) - 1) ^ 2)
    refine HasDerivAt.congr_deriv (f := secondDifferenceBound h) h₄ ?_
    simp
  have h₅ := hasDerivAt_iff_tendsto_slope.1 h₃
  refine h₅.congr fun t ↦ ?_
  have h₆ : secondDifferenceBound h 0 = 0 := by simp [secondDifferenceBound]
  rw [slope_def_field, h₆, sub_zero, sub_zero]

/-- **The Lee–Yang theorem bounds the second difference of the logarithm of the partition function**
in the field `h ≠ 0` by the number of sites, uniformly in the interaction. -/
theorem log_freePartition_add_log_freePartition_le {s : Finset (Sym2 ι)} {a : Sym2 ι → ℝ}
    (ha₀ : ∀ e ∈ s, 0 ≤ a e) (ha₁ : ∀ e ∈ s, a e ≤ 1) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    Real.log (freePartition s a (h + t)) + Real.log (freePartition s a (h - t)) ≤
      2 * Real.log (freePartition s a h) + Fintype.card ι * secondDifferenceBound h t := by
  obtain ⟨c, hcard, hc, hZ⟩ := exists_sq_freePartition_eq fun e he ↦
    abs_le.2 ⟨by linarith [ha₀ e he], ha₁ e he⟩
  have hD : 0 < Real.cosh (2 * h) - 1 := sub_pos.2 (Real.one_lt_cosh.2 (by simpa using hh))
  set B := secondDifferenceBound h t with hB
  have hB₀ : 0 ≤ B := secondDifferenceBound_nonneg h t
  have hBD : 2 * B * (Real.cosh (2 * h) - 1) ^ 2 =
      Real.sinh (2 * t) ^ 2 + 2 * Real.cosh (2 * h) * (Real.cosh (2 * t) - 1) := by
    rw [hB, secondDifferenceBound]
    field_simp
  have hx₀ {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) : 0 ≤ 2 * (Real.cosh u - x) := by
    linarith [Real.one_le_cosh u, (abs_le.1 hx).2]
  have hx₁ {x : ℝ} (hx : |x| ≤ 1) : 2 * (Real.cosh (2 * (h + t)) - x) *
      (2 * (Real.cosh (2 * (h - t)) - x)) ≤
        (1 + 2 * B) * (2 * (Real.cosh (2 * h) - x)) ^ 2 := by
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    have h₁ : (Real.cosh (2 * h) - 1) ^ 2 ≤ (Real.cosh (2 * h) - x) ^ 2 :=
      pow_le_pow_left₀ hD.le (by linarith) 2
    have h₂ : 2 * B * (Real.cosh (2 * h) - 1) ^ 2 ≤ 2 * B * (Real.cosh (2 * h) - x) ^ 2 :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₃ := Real.cosh_sq (2 * h)
    have h₄ := Real.cosh_sq (2 * t)
    have h₅ : Real.cosh (2 * h) * (Real.cosh (2 * t) - 1) * (1 + x) ≥ 0 :=
      mul_nonneg (mul_nonneg (Real.cosh_pos _).le (by linarith [Real.one_le_cosh (2 * t)]))
        (by linarith)
    rw [mul_add 2 h t, mul_sub 2 h t, Real.cosh_add, Real.cosh_sub]
    set S := Real.sinh (2 * h)
    set S' := Real.sinh (2 * t)
    set K := Real.cosh (2 * h)
    set K' := Real.cosh (2 * t)
    have h₆ : 2 * (K * K' + S * S' - x) * (2 * (K * K' - S * S' - x)) =
        4 * ((K - x) ^ 2 + S' ^ 2 - 2 * x * K * (K' - 1)) := by
      linear_combination 4 * K ^ 2 * h₄ + 4 * S' ^ 2 * h₃
    rw [h₆]
    nlinarith
  have hprod : freePartition s a (h + t) ^ 2 * freePartition s a (h - t) ^ 2 ≤
      (1 + 2 * B) ^ Fintype.card ι * (freePartition s a h ^ 2) ^ 2 := by
    simp only [hZ, ← hcard]
    clear hZ hcard
    induction c using Multiset.induction_on with
    | empty => simp
    | cons x c ih =>
      have hxc := hc x (Multiset.mem_cons_self x c)
      have hc := fun y hy ↦ hc y (Multiset.mem_cons_of_mem hy)
      have hnn (u : ℝ) : 0 ≤ (c.map fun x ↦ 2 * (Real.cosh u - x)).prod :=
        Multiset.prod_nonneg fun y hy ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
          exact hx₀ (hc z hz) u
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      calc _ = 2 * (Real.cosh (2 * (h + t)) - x) * (2 * (Real.cosh (2 * (h - t)) - x)) *
            ((c.map fun x ↦ 2 * (Real.cosh (2 * (h + t)) - x)).prod *
              (c.map fun x ↦ 2 * (Real.cosh (2 * (h - t)) - x)).prod) := by ring
        _ ≤ (1 + 2 * B) * (2 * (Real.cosh (2 * h) - x)) ^ 2 * ((1 + 2 * B) ^ c.card *
              ((c.map fun x ↦ 2 * (Real.cosh (2 * h) - x)).prod) ^ 2) :=
            mul_le_mul (hx₁ hxc) (ih hc) (mul_nonneg (hnn _) (hnn _)) (by positivity)
        _ = _ := by ring
  have hp := freePartition_pos (s := s) ha₀
  have hlog := Real.log_le_log (by have := hp (h + t); have := hp (h - t); positivity) hprod
  have h₁ : Real.log (1 + 2 * B) ≤ 2 * B := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * B)
    linarith
  have h₂ : (Fintype.card ι : ℝ) * Real.log (1 + 2 * B) ≤ Fintype.card ι * (2 * B) :=
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  rw [Real.log_mul (pow_pos (hp _) 2).ne' (pow_pos (hp _) 2).ne',
    Real.log_mul (by positivity) (pow_pos (pow_pos (hp _) 2) 2).ne'] at hlog
  simp only [Real.log_pow] at hlog
  push_cast at hlog
  linarith

end TruthMines.Core.Probability.StatMech
