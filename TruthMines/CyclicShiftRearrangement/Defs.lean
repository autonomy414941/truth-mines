import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Core Definitions for Weighted Cyclic Shifts and Numerical Range Rearrangements

This module defines the weighted cyclic shift matrix `S(w)` on `Fin n`, its action on
`EuclideanSpace ℂ (Fin n)`, the true numerical range `W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` (with no
proxies), the least-rearrangement predicate `HasLeastRearrangement`, the doubled Hermitian part
`H_θ(A) = e^{iθ} A + e^{-iθ} Aᴴ`, the directional support maximum `λ_θ(A)`, and the dihedral
permutation predicate `IsDihedralPerm`.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace TruthMines.CyclicShiftRearrangement

/-- The weighted cyclic shift matrix `S(w)` of order `n`, with `S(w)_{j, j+1 mod n} = w_j` and
all other entries zero. -/
def weightedCyclicShift {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i.val + 1) % n = j.val then (w i : ℂ) else 0

/-- Linear action of a complex `n × n` matrix on `EuclideanSpace ℂ (Fin n)`. -/
def matApply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

/-- Quadratic form / Rayleigh value `x^* A x = ⟪x, A x⟫_ℂ` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  @inner ℂ _ _ x (matApply A x)

/-- True numerical range `W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` of `A` on `EuclideanSpace ℂ (Fin n)`. -/
def numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z : ℂ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ rayleigh A x = z}

/-- A weight vector `w : Fin n → ℝ` admits a least rearrangement if some permutation `σ` has
`W(S(w ∘ σ)) ⊆ W(S(w ∘ τ))` for every permutation `τ` of `Fin n`. -/
def HasLeastRearrangement {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
    numericalRange (weightedCyclicShift (w ∘ σ)) ⊆
      numericalRange (weightedCyclicShift (w ∘ τ))

/-- Doubled Hermitian part `H_θ(A) = e^{iθ} A + e^{-iθ} Aᴴ`. -/
noncomputable def hermitianPart {n : ℕ} (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) • A + Complex.exp (-((θ : ℂ) * Complex.I)) • Aᴴ

/-- Directional doubled support value `λ_θ(A) = sup_{‖x‖=1} Re ⟪x, H_θ(A) x⟫`. -/
noncomputable def supportMax {n : ℕ} (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ (rayleigh (hermitianPart θ A) x).re = r}

/-- Shorthand for the doubled Hermitian part of a weighted cyclic shift `S(w)`. -/
noncomputable abbrev shiftHermitian {n : ℕ} (θ : ℝ) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  hermitianPart θ (weightedCyclicShift w)

/-- Shorthand for the doubled directional support `λ_θ(w)` of `S(w)`. -/
noncomputable abbrev shiftSupport {n : ℕ} (θ : ℝ) (w : Fin n → ℝ) : ℝ :=
  supportMax θ (weightedCyclicShift w)

/-- Dihedral permutations of `Fin n`: cyclic shifts `i ↦ (i + s) % n` and reversals
`i ↦ (s + (n - 1 - i)) % n`. -/
def IsDihedralPerm {n : ℕ} (P : Equiv.Perm (Fin n)) : Prop :=
  ∃ s : ℕ, (∀ i : Fin n, (P i).val = (i.val + s) % n) ∨
           (∀ i : Fin n, (P i).val = (s + (n - 1 - i.val)) % n)

/-! ### Basic Rayleigh and Hermitian identities -/

lemma rayleigh_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh A x = ∑ i : Fin n, star (x.ofLp i) * ∑ j : Fin n, A i j * x.ofLp j := by
  unfold rayleigh matApply
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct]
  rw [mul_comm]
  rfl

lemma rayleigh_weightedCyclicShift {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (weightedCyclicShift w) x =
      ∑ i : Fin n, star (x.ofLp i) * (w i : ℂ) * x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  rw [rayleigh_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ j : Fin n, weightedCyclicShift w i j * x.ofLp j =
      (w i : ℂ) * x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
    rw [Finset.sum_eq_single ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩]
    · simp [weightedCyclicShift]
    · intro j _ hj
      have hne : (i.val + 1) % n ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [weightedCyclicShift, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hinner, mul_assoc]

lemma rayleigh_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (A + B) x = rayleigh A x + rayleigh B x := by
  simp only [rayleigh_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma rayleigh_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (A - B) x = rayleigh A x - rayleigh B x := by
  simp only [rayleigh_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma rayleigh_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (c • A) x = c * rayleigh A x := by
  simp only [rayleigh_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma rayleigh_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh Aᴴ x = star (rayleigh A x) := by
  simp only [rayleigh_eq_sum, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma rayleigh_hermitian_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    star (rayleigh H x) = rayleigh H x := by
  rw [← rayleigh_conjTranspose, hH.eq]

lemma rayleigh_hermitian_im {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    (rayleigh H x).im = 0 := by
  have h := congrArg Complex.im (rayleigh_hermitian_conj hH x)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

lemma rayleigh_hermitian_ofReal {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh H x = ((rayleigh H x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [rayleigh_hermitian_im hH x]

lemma isHermitian_hermitianPart {n : ℕ} (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart θ A).IsHermitian := by
  unfold Matrix.IsHermitian hermitianPart
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose]
  have h1 : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have h2 : star (Complex.exp (-((θ : ℂ) * Complex.I))) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  rw [h1, h2, add_comm]

lemma rayleigh_hermitianPart_re {n : ℕ} (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (rayleigh (hermitianPart θ A) x).re =
      2 * (Complex.exp ((θ : ℂ) * Complex.I) * rayleigh A x).re := by
  unfold hermitianPart
  rw [rayleigh_add, rayleigh_smul, rayleigh_smul, rayleigh_conjTranspose]
  have hstar : Complex.exp (-((θ : ℂ) * Complex.I)) * star (rayleigh A x) =
      star (Complex.exp ((θ : ℂ) * Complex.I) * rayleigh A x) := by
    rw [star_mul, Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  rw [hstar, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

lemma weightedCyclicShift_add {n : ℕ} (u v : Fin n → ℝ) :
    weightedCyclicShift (u + v) = weightedCyclicShift u + weightedCyclicShift v := by
  ext i j
  simp only [weightedCyclicShift, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs
  · push_cast; ring
  · simp

lemma weightedCyclicShift_sub {n : ℕ} (u v : Fin n → ℝ) :
    weightedCyclicShift (u - v) = weightedCyclicShift u - weightedCyclicShift v := by
  ext i j
  simp only [weightedCyclicShift, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · push_cast; ring
  · simp

lemma weightedCyclicShift_smul {n : ℕ} (a : ℝ) (u : Fin n → ℝ) :
    weightedCyclicShift (a • u) = (a : ℂ) • weightedCyclicShift u := by
  ext i j
  simp only [weightedCyclicShift, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · simp

lemma hermitianPart_add {n : ℕ} (θ : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart θ (A + B) = hermitianPart θ A + hermitianPart θ B := by
  unfold hermitianPart
  rw [Matrix.conjTranspose_add, smul_add, smul_add]
  abel

lemma hermitianPart_sub {n : ℕ} (θ : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart θ (A - B) = hermitianPart θ A - hermitianPart θ B := by
  unfold hermitianPart
  rw [Matrix.conjTranspose_sub, smul_sub, smul_sub]
  abel

lemma hermitianPart_smul_real {n : ℕ} (θ : ℝ) (a : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart θ ((a : ℂ) • A) = (a : ℂ) • hermitianPart θ A := by
  unfold hermitianPart
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_add]
  simp only [smul_smul, mul_comm]

lemma continuous_rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ rayleigh A x) := by
  have heq : (fun x : EuclideanSpace ℂ (Fin n) ↦ rayleigh A x) =
      fun x ↦ ∑ i : Fin n, star (x.ofLp i) * ∑ j : Fin n, A i j * x.ofLp j :=
    funext (rayleigh_eq_sum A)
  rw [heq]
  have hcoord : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (continuous_star.comp (hcoord i)).mul
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hcoord j))

lemma rayleigh_norm_one_mul_phase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (hc : ‖c‖ = 1) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh A (c • x) = rayleigh A x := by
  simp only [rayleigh_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hof : ∀ k : Fin n, (c • x).ofLp k = c * x.ofLp k := fun _ ↦ rfl
  simp only [hof, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc star (x.ofLp i) * star c * (A i j * (c * x.ofLp j))
      = (star c * c) * (star (x.ofLp i) * (A i j * x.ofLp j)) := by ring
    _ = star (x.ofLp i) * (A i j * x.ofLp j) := by rw [hsc, one_mul]

lemma isDihedralPerm_one (n : ℕ) : IsDihedralPerm (1 : Equiv.Perm (Fin n)) :=
  ⟨0, Or.inl fun i ↦ by simp [Nat.mod_eq_of_lt i.isLt]⟩

lemma isDihedralPerm_inv {n : ℕ} {P : Equiv.Perm (Fin n)} (hP : IsDihedralPerm P) :
    IsDihedralPerm P⁻¹ := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, Or.inl fun i ↦ Fin.elim0 i⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  rcases hP with ⟨s, hshift | hrev⟩
  · refine ⟨n - s % n, Or.inl fun i ↦ ?_⟩
    have h1 := hshift (P⁻¹ i)
    have hp : P (P⁻¹ i) = i := Equiv.apply_symm_apply P i
    rw [hp] at h1
    have hlt1 : (P⁻¹ i).val < n := (P⁻¹ i).isLt
    have hlt2 : i.val < n := i.isLt
    have hmod : (P⁻¹ i).val % n = (i.val + (n - s % n)) % n := by
      have hsum : ((P⁻¹ i).val + s) % n = i.val % n := by rw [← h1, Nat.mod_eq_of_lt hlt2]
      have hadd : (((P⁻¹ i).val + s) + (n - s % n)) % n = (i.val + (n - s % n)) % n := by
        rw [Nat.add_mod, hsum, ← Nat.add_mod]
      have hlhs : (((P⁻¹ i).val + s) + (n - s % n)) % n = (P⁻¹ i).val % n := by
        have hsle : s % n ≤ n := le_of_lt (Nat.mod_lt s hn0)
        have hdiv : s = n * (s / n) + s % n := (Nat.div_add_mod s n).symm
        have hmul : (s / n + 1) * n = n * (s / n) + n := by ring
        calc (((P⁻¹ i).val + s) + (n - s % n)) % n
            = ((P⁻¹ i).val + (s / n + 1) * n) % n := by
                congr 1; omega
          _ = (P⁻¹ i).val % n := Nat.add_mul_mod_self_right _ _ _
      rw [← hlhs, hadd]
    rwa [Nat.mod_eq_of_lt hlt1] at hmod
  · refine ⟨s, Or.inr fun i ↦ ?_⟩
    have h1 := hrev (P⁻¹ i)
    have hp : P (P⁻¹ i) = i := Equiv.apply_symm_apply P i
    rw [hp] at h1
    have hlt1 : (P⁻¹ i).val < n := (P⁻¹ i).isLt
    have hlt2 : i.val < n := i.isLt
    have hrev_inv : (s + (n - 1 - i.val)) % n = (P⁻¹ i).val % n := by
      have hsum : (s + (n - 1 - (P⁻¹ i).val)) % n = i.val % n := by
        rw [← h1, Nat.mod_eq_of_lt hlt2]
      have hs_eq : (s + (n - 1 - i.val)) % n = (s + (n - 1) - i.val) % n := by
        congr 1; omega
      have hadd : (i.val + (P⁻¹ i).val) % n = (s + (n - 1)) % n := by
        calc (i.val + (P⁻¹ i).val) % n
            = ((s + (n - 1 - (P⁻¹ i).val)) % n + (P⁻¹ i).val % n) % n := by
                rw [Nat.add_mod, hsum]
          _ = ((s + (n - 1 - (P⁻¹ i).val)) + (P⁻¹ i).val) % n := (Nat.add_mod _ _ _).symm
          _ = (s + (n - 1)) % n := by congr 1; omega
      have hadd2 : (i.val + (s + (n - 1 - i.val))) % n = (s + (n - 1)) % n := by
        congr 1; omega
      have hdiff : ((s + (n - 1 - i.val)) + (n - i.val) + i.val) % n =
          ((P⁻¹ i).val + (n - i.val) + i.val) % n := by
        calc ((s + (n - 1 - i.val)) + (n - i.val) + i.val) % n
            = ((i.val + (s + (n - 1 - i.val))) + (n - i.val)) % n := by congr 1; omega
          _ = ((i.val + (s + (n - 1 - i.val))) % n + (n - i.val) % n) % n := Nat.add_mod _ _ _
          _ = ((i.val + (P⁻¹ i).val) % n + (n - i.val) % n) % n := by rw [hadd2, hadd]
          _ = ((i.val + (P⁻¹ i).val) + (n - i.val)) % n := (Nat.add_mod _ _ _).symm
          _ = ((P⁻¹ i).val + (n - i.val) + i.val) % n := by congr 1; omega
      have hl : ((s + (n - 1 - i.val)) + (n - i.val) + i.val) % n = (s + (n - 1 - i.val)) % n := by
        calc ((s + (n - 1 - i.val)) + (n - i.val) + i.val) % n
            = ((s + (n - 1 - i.val)) + n) % n := by congr 1; omega
          _ = (s + (n - 1 - i.val)) % n := Nat.add_mod_right _ _
      have hr : ((P⁻¹ i).val + (n - i.val) + i.val) % n = (P⁻¹ i).val % n := by
        calc ((P⁻¹ i).val + (n - i.val) + i.val) % n
            = ((P⁻¹ i).val + n) % n := by congr 1; omega
          _ = (P⁻¹ i).val % n := Nat.add_mod_right _ _
      rw [← hl, ← hr, hdiff]
    rw [Nat.mod_eq_of_lt hlt1] at hrev_inv
    exact hrev_inv.symm

end TruthMines.CyclicShiftRearrangement
