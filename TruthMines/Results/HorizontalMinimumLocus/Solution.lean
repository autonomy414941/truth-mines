module

public import TruthMines.Results.HorizontalMinimumLocus.Statement
import TruthMines.Results.HorizontalMinimumLocus.Necessity

/-!
# The weight criterion and failure of finite correction for unbounded exponents
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HorizontalMinimumLocus

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- An exact criterion for all indicator polynomials, for arbitrary exponents. -/
theorem realization : Claim.realization := by
  intro p hp m a c
  constructor
  · rintro ⟨μ, hμ⟩
    exact necessary hμ
  · intro h
    obtain ⟨μ, hμ, _⟩ := construct h
    exact ⟨μ, hμ⟩

variable {m : ℕ → ℕ}

private def recordAt (m : ℕ → ℕ) (i : ℕ) : Prop :=
  0 < m i ∧ ∀ j < i, m j < m i

private def signs (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ) (A : Finset ℕ) : ℤ_[p] :=
  ∏ i ∈ A, if recordAt m i then -1 else 0

private theorem geometric (n : ℕ) : ∑ i ∈ range n, p^i ≤ p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    exact (Nat.add_le_add_right ih _).trans
      ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (Fact.out : p.Prime).two_le))

private theorem weight_record (A : Finset ℕ) (h : ∀ i ∈ A, recordAt m i) :
    WithinWeight p m 1 A := by
  let N := A.sup m
  let g i := N - m i
  have hinj : Set.InjOn g ↑A := by
    intro i hi j hj e
    have hi' : m i ≤ N := le_sup (show i ∈ A from hi)
    have hj' : m j ≤ N := le_sup (show j ∈ A from hj)
    change N - m i = N - m j at e
    rcases lt_trichotomy i j with ht|rfl|ht
    · have := (h j hj).2 i ht
      omega
    · rfl
    · have := (h i hi).2 j ht
      omega
  have he : A.image g ⊆ range N := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' : m i ≤ N := le_sup hi
    have := (h i hi).1
    rw [mem_range]
    exact Nat.sub_lt (lt_of_lt_of_le this hi') this
  unfold WithinWeight
  rw [one_mul]
  calc
    _ = ∑ j ∈ A.image g, p^j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range N, p^j := sum_le_sum_of_subset_of_nonneg he (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ _ := geometric _

private theorem signs_ok (A : Finset ℕ) (h : ¬ WithinWeight p m 1 A) :
    ‖signs p m A‖ < 1 := by
  have hn : ¬∀ i ∈ A, recordAt m i := fun hh ↦ h (weight_record _ hh)
  simp [signs, prod_ite_zero, hn]

private theorem signs_zero (χ : Character p m) (s : Finset ℕ) (i : ℕ) (hi : i ∈ s)
    (hm : recordAt m i) (hf : full χ i = 1) : pattern (signs p m) s χ = 0 := by
  unfold pattern signs
  simp_rw [map_prod, ← prod_mul_distrib]
  rw [← prod_one_add]
  exact prod_eq_zero hi (by simp [hm, hf])

private theorem next_record (hu : ∀ B, ∃ i, B < m i) (s : Finset ℕ) :
    ∃ i ∉ s, recordAt m i := by
  have ht := hu (s.sup m)
  have hh := Nat.find_spec ht
  refine ⟨Nat.find ht, fun hi ↦ (not_le.mpr hh) (le_sup hi),
    (Nat.zero_le _).trans_lt hh, ?_⟩
  exact fun j hj ↦ (le_of_not_gt (Nat.find_min ht hj)).trans_lt hh


/-- Kriz–Nordentoft's finite-correction conclusion cannot hold in general
for any horizontal group of unbounded exponent, even at an attained minimum. -/
theorem unbounded : Claim.unbounded := by
  intro p hp m hu
  obtain ⟨μ, hμ, h₀⟩ := construct (signs_ok (p := p) (m := m))
  have ht : FiniteChar (1 : Character p m) := ⟨∅, on_one _⟩
  refine ⟨μ, ⟨ht, ?_⟩, ?_, ?_⟩
  · rw [fourier_eq μ ht (on_one ∅), h₀]
    simp [signs]
  · intro χ hχ
    have h := (show Red (evaluate χ (μ.layer hχ.choose) / (p : ℂ_[p]) ^ 1)
        (pattern (signs p m) hχ.choose χ) from
      ⟨pattern_le _ _ _, hμ _ _ hχ.choose_spec⟩).bound
    rw [pow_one, norm_div, div_le_one (prime_pos p)] at h
    exact h
  · intro U hU
    let s := U.attach.biUnion (fun τ ↦ (hU τ.1 τ.2).choose)
    have hs (τ : Character p m) (hτ : τ ∈ U) : OnCoords τ s :=
      (hU τ hτ).choose_spec.mono
        (subset_biUnion_of_mem (fun τ : U ↦ (hU τ.1 τ.2).choose)
          (mem_attach U ⟨τ, hτ⟩))
    obtain ⟨i, hi, hm⟩ := next_record hu s
    obtain ⟨ψ, hψ, hroot, horder⟩ := coordinate_exists p m i
    refine ⟨ψ, m i + 1, ⟨_, hψ⟩, ?_, horder, ?_⟩
    · intro e
      have hh := hroot.pow_ne_one_of_pos_of_lt (pow_ne_zero (m i) (Fact.out : p.Prime).ne_zero)
        (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self _))
      simp [e] at hh
    · intro n hn τ hτ
      have ht' := hs τ hτ
      have hc : OnCoords (ψ^n * τ) (insert i s) :=
        ((hψ.pow n).mono (singleton_subset_iff.mpr (mem_insert_self _ _))).mul
          (ht'.mono (subset_insert _ _))
      have he := hμ _ _ hc
      rw [signs_zero _ _ i (mem_insert_self _ _) hm (axis_generator hroot hn (ht'.off hi)),
        sub_zero, pow_one, norm_div, div_lt_one (prime_pos p)] at he
      have hf : FiniteChar (ψ^n * τ) := ⟨_, hc⟩
      refine ⟨hf, ?_⟩
      rwa [fourier_eq μ hf hc]

end TruthMines.Results.HorizontalMinimumLocus
