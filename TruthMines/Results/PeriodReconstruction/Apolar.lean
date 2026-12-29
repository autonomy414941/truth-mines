module

public import TruthMines.Results.PeriodReconstruction.Statement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Apolar duality and homogeneous representatives of the conormal form. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable {I : Ideal (MvPolynomial σ K)} {φ ψ : MvPolynomial σ K →ₗ[K] K} {N d : ℕ}

/-- Any test with one factor in degree strictly above N vanishes. -/
theorem AtDegree.high_left (h : AtDegree φ N) {p : MvPolynomial σ K} {i : ℕ}
    (hp : p.IsHomogeneous i) (hi : N < i) (q : MvPolynomial σ K) : φ (p * q) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    exact h _ (i + u.degree) (hp.mul (isHomogeneous_monomial a rfl)) (by omega)
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

/-- Restricting the second slot to total degree at most N does not
enlarge the left kernel. This is the only finiteness needed here. -/
theorem represent [Fintype σ] (h : AtDegree φ N) (ha : Apolar I φ)
    (f : MvPolynomial σ K →ₗ[K] K) (hf : ∀ p ∈ I, f p = 0) :
    ∃ r : MvPolynomial σ K, ∀ q, φ (r * q) = f q := by
  let U := restrictTotalDegree σ K N
  let B : MvPolynomial σ K →ₗ[K] U →ₗ[K] K := ((LinearMap.mul K (MvPolynomial σ K)).flip.compr₂ φ).compl₂ U.subtype
  have hk : f ∈ B.ker.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator f).mpr ?_
    intro p hp
    apply hf
    apply (ha p).mpr
    intro q
    induction q using MvPolynomial.induction_on' with
    | monomial u a =>
      have hu := isHomogeneous_monomial (d := u) a rfl
      rw [mul_comm]
      by_cases hl : u.degree ≤ N
      · have hm : monomial u a ∈ U :=
          (mem_restrictTotalDegree σ N _).mpr (hu.totalDegree_le.trans hl)
        have hz : B p = 0 := hp
        exact DFunLike.congr_fun hz (⟨monomial u a, hm⟩ : U)
      · exact h.high_left hu (by omega) p
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hk
  obtain ⟨r, hr⟩ := hk
  exact ⟨r, fun q => DFunLike.congr_fun hr q⟩

private theorem trim (h : AtDegree φ N) (h' : AtDegree ψ (N+d))
    {p : MvPolynomial σ K} {b : ℕ} (hp : p.IsHomogeneous b) {r : MvPolynomial σ K}
    (hr : ∀ q, φ (r*q) = ψ (p*q)) (hdb : d ≤ b) (q : MvPolynomial σ K) :
    φ (homogeneousComponent (b-d) r * q) = ψ (p*q) := by
  induction q using MvPolynomial.induction_on' with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, mul_add, map_add]
  | monomial u a =>
    have hu := isHomogeneous_monomial (d := u) a rfl
    by_cases hs : b + u.degree = N + d
    · rw [← hr]
      generalize r = s
      induction s using MvPolynomial.induction_on' with
      | monomial w x =>
        have hw := isHomogeneous_monomial (d := w) x rfl
        rw [homogeneousComponent_of_mem hw]
        split
        · rfl
        · rw [zero_mul, map_zero, h _ _ (hw.mul hu) (by omega)]
      | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_mul, map_add]
    · rw [h' _ _ (hp.mul hu) hs, h _ _
        ((homogeneousComponent_isHomogeneous _ _).mul hu) (by omega)]

/-- The degree of a nonzero lift r is b−d. The conclusion encodes
negative degrees without assigning a natural number to a negative index. -/
theorem representProduct [Fintype σ] (h : AtDegree φ N)
    (h' : AtDegree ψ (N+d)) (ha : Apolar I φ)
    (hc : ∀ P ∈ I ^ 3, ψ P = 0) {p : MvPolynomial σ K} {b : ℕ}
    (hp : p.IsHomogeneous b) (hm : p ∈ I ^ 2) :
    ∃ r : MvPolynomial σ K, (∀ q, φ (r*q) = ψ (p*q)) ∧
        (r ≠ 0 → d ≤ b ∧ r.IsHomogeneous (b-d)) := by
  have hz (q : MvPolynomial σ K) (hq : q ∈ I) : ψ (p * q) = 0 := by
    apply hc
    rw [pow_succ]
    exact Ideal.mul_mem_mul hm hq
  by_cases hb : d ≤ b
  · obtain ⟨r, hr⟩ := represent h ha (ψ.comp (LinearMap.mul K (MvPolynomial σ K) p)) hz
    exact ⟨_, trim h h' hp hr hb, fun _ => ⟨hb, homogeneousComponent_isHomogeneous _ _⟩⟩
  refine ⟨0, ?_, fun hn => (hn rfl).elim⟩
  intro q
  rw [zero_mul, map_zero]
  symm
  induction q using MvPolynomial.induction_on' with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | monomial u a =>
    have hu := isHomogeneous_monomial (d := u) a rfl
    by_cases hl : u.degree ≤ N
    · exact h' _ _ (hp.mul hu) (by omega)
    · exact hz _ ((ha _).mpr (h.high_left hu (by omega)))

end TruthMines.Results.PeriodReconstruction
