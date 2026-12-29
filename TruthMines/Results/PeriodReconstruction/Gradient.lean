module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Jacobian

/-! A full-rank coefficient matrix for a homogeneous system in the parameter ideal. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

private theorem coefficient {n : ℕ} {g : MvPolynomial σ K} (hg : g.IsHomogeneous n)
    (m : ℕ) (p : MvPolynomial σ K) :
    ∃ b : MvPolynomial σ K, homogeneousComponent m (p*g) = b*g ∧
      (m < n → b = 0) ∧ (m = n → ∃ c : K, b = C c) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, ha', ha''⟩ := hp
    obtain ⟨b, hb, hb', hb''⟩ := hq
    refine ⟨a+b, ?_, ?_, ?_⟩
    · rw [add_mul, map_add, ha, hb, add_mul]
    · intro h
      rw [ha' h, hb' h, add_zero]
    · intro h
      obtain ⟨u, rfl⟩ := ha'' h
      obtain ⟨v, rfl⟩ := hb'' h
      exact ⟨u+v, (map_add C u v).symm⟩
  | monomial u a =>
    have hu := isHomogeneous_monomial (d := u) a rfl
    rw [homogeneousComponent_of_mem (hu.mul hg)]
    split
    next hs =>
      refine ⟨monomial u a, rfl, by omega, fun hm => ?_⟩
      have h0 : (monomial u a).IsHomogeneous 0 := by rwa [show u.degree = 0 by omega] at hu
      exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h0)⟩
    next => exact ⟨0, (zero_mul _).symm, fun _ => rfl, fun _ => ⟨0, (map_zero C).symm⟩⟩

variable [Fintype σ]

private theorem equations {g : σ → MvPolynomial σ K} {e : σ → ℕ} (hg : ∀ i, (g i).IsHomogeneous (e i))
    {m : ℕ} {u : MvPolynomial σ K} (hu : u.IsHomogeneous m) (hm : u ∈ Ideal.span (Set.range g)) :
    ∃ b : σ → MvPolynomial σ K, (∑ i, b i * g i) = u ∧
      ∀ i, (m < e i → b i = 0) ∧ (m = e i → ∃ c : K, b i = C c) := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  choose b hb hr using fun i => coefficient (hg i) m (q i)
  refine ⟨b, ?_, hr⟩
  simp_rw [← hb, ← map_sum, hq, homogeneousComponent_eq_self hu]

/-- Full rank follows by factoring a matrix for the coordinate
equations of the second parameter system. -/
private theorem full_rank [CharZero K] [DecidableEq σ]
    (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (A : Matrix σ σ (MvPolynomial σ K)) (L : ℕ)
    (hp : ∀ i, (X i : MvPolynomial σ K) ^ (L+1) ∈ Ideal.span (Set.range (A *ᵥ g))) :
    A.det ≠ 0 := by
  let D := Matrix.of fun i j => C (↑(e i) : K)⁻¹ * jac g i j
  have hD : D *ᵥ X = g := by
    funext i
    change (∑ j, C (↑(e i) : K)⁻¹ * jac g i j * X j) = _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change C (↑(e i) : K)⁻¹ * (jac g *ᵥ X) i = _
    rw [eulerRows g e hg, ← mul_assoc, ← C_eq_coe_nat, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (he i).ne'), map_one, one_mul]
  have hm : (A*D) *ᵥ X = A *ᵥ g := by rw [← mulVec_mulVec, hD]
  have hn := det_survives (A*D) L (by rw [hm]; exact hp)
  intro hz
  apply hn
  rw [det_mul, hz, zero_mul]
  exact Ideal.zero_mem _

/-- Every generator has degree at most m. A linear functional vanishing
on the degree-m system and on all multiples of smaller generators also
vanishes on the generators of degree m. -/
theorem gradient_span [CharZero K]
    (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (u : σ → MvPolynomial σ K) (m L : ℕ) (hu : ∀ k, (u k).IsHomogeneous m)
    (hm : ∀ k, u k ∈ Ideal.span (Set.range g))
    (hp : ∀ i, (X i : MvPolynomial σ K) ^ (L+1) ∈ Ideal.span (Set.range u)) :
    (∀ i, e i ≤ m) ∧
    ∀ f : MvPolynomial σ K →ₗ[K] K, (∀ k, f (u k) = 0) →
      (∀ i, e i < m → ∀ p : MvPolynomial σ K, f (p * g i) = 0) → ∀ i, f (g i) = 0 := by
  classical
  choose b hb hr using fun k => equations hg (hu k) (hm k)
  let A := Matrix.of b
  have hA : A *ᵥ g = u := funext hb
  have hn := full_rank g e he hg A L (by rw [hA]; exact hp)
  have hl (i : σ) : e i ≤ m := by
    by_contra! h
    exact hn (det_eq_zero_of_column_eq_zero i fun k => (hr k i).1 h)
  refine ⟨hl, ?_⟩
  intro f hf hlow
  let w : σ → MvPolynomial σ K := fun i => C (f (g i))
  have hw (k i : σ) : A k i * w i = C (f (A k i * g i)) := by
    rcases (hl i).eq_or_lt with h|h
    · obtain ⟨x, hx⟩ := (hr k i).2 h.symm
      change A k i = C x at hx
      rw [hx, C_mul' (a := x) (p := g i), map_smul, smul_eq_mul, map_mul]
    · have hi : w i = 0 := by
        simpa [w] using congrArg (C (σ := σ)) (hlow i h 1)
      rw [hi, mul_zero, hlow i h, map_zero]
  have hz (k : σ) : (A *ᵥ w) k = 0 := by
    change ∑ i, A k i * w i = 0
    simp_rw [hw, ← map_sum]
    change C (f ((A *ᵥ g) k)) = 0
    rw [hA, hf, map_zero]
  intro i
  have heq := cramer_image (RingHom.id ((MvPolynomial σ K))) A w i
  have hx : A.det * w i = 0 := by
    simpa only [RingHom.id_apply, hz, mul_zero, sum_const_zero, eq_comm] using heq
  exact C_injective σ K ((mul_eq_zero.mp hx).resolve_left hn |>.trans (map_zero C).symm)

end TruthMines.Results.PeriodReconstruction
