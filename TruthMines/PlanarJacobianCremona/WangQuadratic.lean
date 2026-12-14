import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import TruthMines.PlanarJacobianCremona.KellerFullness

/-!
# Wang's Quadratic Planar Jacobian Conjecture Theorem (`[K(x, y) : K(F₁, F₂)] ≠ 2`)

Building directly on `KellerFullness.lean` (coprimality preservation, squarefreeness preservation,
and algebraic fullness `K(F₁, F₂) ∩ K[x, y] = K[F₁, F₂]`), we prove Stuart S.-S. Wang's degree-2
planar Jacobian Conjecture theorem (*J. Algebra* 65 (1980), 453–494, Theorem 13) in full
characteristic-zero generality:

1. **Quadratic Radical Closure (`sq_mem_kellerSubfield_imp_mem`)**:
   for any planar Keller pair `(F₁, F₂)` over a characteristic-zero field `K`, the rational
   function subfield `K(F₁, F₂) ⊆ K(x, y)` is quadratically closed inside `K(x, y)` (`g₀² ∈ K(F₁, F₂)
   ⟹ g₀ ∈ K(F₁, F₂)`).
2. **Wang's Degree-2 Impossibility Theorem (`wang_quadratic_jacobian_theorem_1980`)**:
   `Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≠ 2`.
3. **Birational/Quadratic Automorphism Corollary (`keller_automorphism_of_finrank_le_two`)**:
   if `1 ≤ [K(x, y) : K(F₁, F₂)] ≤ 2`, then `Algebra.adjoin K {F₁, F₂} = ⊤` (`K[F₁, F₂] = K[x, y]`).

This directly discharges the quadratic field-extension branch (`[K(x, y) : K(F₁, F₂)] = 2`,
including all non-collinear quadratic / conic curves `deg p ≤ 2 ∧ deg q ≤ 2`, where
`deg(q' p - p' q) ≤ 2`; note by contrast that higher-degree rectifiable curves such as
`(p, q) = (w, w³)` have `q' p - p' q = 2 w³` and generic fiber degree `3`, not `2`) under
arbitrary-depth two-sided birational Cremona transformations `Φ, Ψ ∈ Cr₂(K)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

section SquarefreeUFDHelpers

variable {K : Type*} [Field K]

private theorem totalDegree_pos_of_not_isUnit {P : MvPolynomial (Fin 2) K}
    (hP_ne : P ≠ 0) (hP_nu : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra hle
  have htd0 : P.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
  have hPC : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hPC, h0, map_zero])
  exact hP_nu (hPC ▸ (Ne.isUnit hc0).map MvPolynomial.C)

/-- In `K[x, y]`, a squarefree polynomial dividing `G ^ 2` divides `G`. -/
theorem dvd_of_squarefree_of_dvd_sq {S G : MvPolynomial (Fin 2) K}
    (hS : Squarefree S) (hdvd : S ∣ G ^ 2) : S ∣ G := by
  by_cases hS0 : S = 0
  · subst hS0
    rw [zero_dvd_iff, sq_eq_zero_iff] at hdvd
    simp [hdvd]
  induction hn : S.totalDegree using Nat.strong_induction_on generalizing S G with
  | h n ih =>
    by_cases hu : IsUnit S
    · exact hu.dvd
    · obtain ⟨π, hπ_irr, ⟨S₁, rfl⟩⟩ := WfDvdMonoid.exists_irreducible_factor hu hS0
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hS₁_ne : S₁ ≠ 0 := right_ne_zero_of_mul hS0
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      have hS₁_sq : Squarefree S₁ := hS.of_mul_right
      have hπ_ndvd_S₁ : ¬ (π ∣ S₁) := by
        rintro ⟨W, rfl⟩
        exact hπ_irr.not_isUnit (hS π ⟨W, by ring⟩)
      have hπ_dvd_G : π ∣ G := hπ_prime.dvd_of_dvd_pow (dvd_trans ⟨S₁, rfl⟩ hdvd)
      rcases hπ_dvd_G with ⟨G₁, rfl⟩
      rcases hdvd with ⟨Q, hQ⟩
      have hcancel : S₁ * Q = π * G₁ ^ 2 := by
        apply mul_left_cancel₀ hπ_ne
        calc π * (S₁ * Q) = (π * S₁) * Q := by ring
          _ = (π * G₁) ^ 2 := hQ.symm
          _ = π * (π * G₁ ^ 2) := by ring
      have hrel_S₁_π : IsRelPrime S₁ π :=
        ((Irreducible.isRelPrime_iff_not_dvd hπ_irr).mpr hπ_ndvd_S₁).symm
      have hS₁_dvd_G₁_sq : S₁ ∣ G₁ ^ 2 :=
        hrel_S₁_π.dvd_of_dvd_mul_left ⟨Q, hcancel.symm⟩
      have hπ_td : 0 < π.totalDegree :=
        totalDegree_pos_of_not_isUnit hπ_ne hπ_irr.not_isUnit
      have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hS₁_ne
      have hS₁_dvd_G₁ : S₁ ∣ G₁ :=
        ih S₁.totalDegree (by omega) hS₁_sq hS₁_dvd_G₁_sq hS₁_ne rfl
      exact mul_dvd_mul_left π hS₁_dvd_G₁

/-- Integral closure of the UFD `K[x, y]` for square roots in `K(x, y)`:
if `g ^ 2 = algebraMap D` in `FractionRing (MvPolynomial (Fin 2) K)`, then `g` lies in `K[x, y]`. -/
theorem exists_mvPoly_of_sq_eq_algebraMap
    {g : FractionRing (MvPolynomial (Fin 2) K)} {D : MvPolynomial (Fin 2) K}
    (hsq : g ^ 2 = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D) :
    ∃ G : MvPolynomial (Fin 2) K,
      g = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G ∧
        G ^ 2 = D := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))) :=
    IsFractionRing.injective _ _
  obtain ⟨A, B, hB_mem, hAB⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) g
  have hB_ne : B ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB_mem
  have hBF_ne :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B ≠ 0 :=
    fun h0 => hB_ne (hinj (by simpa using h0))
  have hpoly : A ^ 2 = B ^ 2 * D := by
    apply hinj
    rw [map_pow, map_mul, map_pow]
    calc (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) A) ^ 2
        = ((algebraMap _ _ A / algebraMap _ _ B) * algebraMap _ _ B) ^ 2 := by
            rw [div_mul_cancel₀ _ hBF_ne]
      _ = g ^ 2 * (algebraMap _ _ B) ^ 2 := by rw [hAB, mul_pow]
      _ = (algebraMap _ _ B) ^ 2 * algebraMap _ _ D := by rw [hsq, mul_comm]
  have hB_dvd_A : B ∣ A := by
    have haux : ∀ (n : ℕ) (A' B' : MvPolynomial (Fin 2) K),
        B'.totalDegree = n → B' ≠ 0 → A' ^ 2 = B' ^ 2 * D → B' ∣ A' := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro A' B' hn hB'_ne hpoly'
        by_cases hrel : IsRelPrime A' B'
        · have hB'_dvd_Asq : B' ∣ A' ^ 2 := ⟨B' * D, by linear_combination hpoly'⟩
          by_cases hBu : IsUnit B'
          · exact hBu.dvd
          · exfalso
            obtain ⟨π, hπ_irr, hπ_dvd_B⟩ := WfDvdMonoid.exists_irreducible_factor hBu hB'_ne
            have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
            have hπ_dvd_A : π ∣ A' := hπ_prime.dvd_of_dvd_pow (hπ_dvd_B.trans hB'_dvd_Asq)
            exact hπ_irr.not_isUnit (hrel hπ_dvd_A hπ_dvd_B)
        · unfold IsRelPrime at hrel
          push Not at hrel
          rcases hrel with ⟨d, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩, hd_nonunit⟩
          have hd_ne : d ≠ 0 := left_ne_zero_of_mul hB'_ne
          have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul hB'_ne
          have hd_td : 0 < d.totalDegree := totalDegree_pos_of_not_isUnit hd_ne hd_nonunit
          have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hd_ne hB₁_ne
          have hpoly₁ : A₁ ^ 2 = B₁ ^ 2 * D := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
            calc d ^ 2 * A₁ ^ 2 = (d * A₁) ^ 2 := by ring
              _ = (d * B₁) ^ 2 * D := hpoly'
              _ = d ^ 2 * (B₁ ^ 2 * D) := by ring
          exact mul_dvd_mul_left d (ih B₁.totalDegree (by omega) A₁ B₁ rfl hB₁_ne hpoly₁)
    exact haux B.totalDegree A B rfl hB_ne hpoly
  rcases hB_dvd_A with ⟨G, rfl⟩
  refine ⟨G, ?_, ?_⟩
  · rw [← hAB, map_mul, mul_div_cancel_left₀ _ hBF_ne]
  · apply mul_left_cancel₀ (pow_ne_zero 2 hB_ne)
    calc B ^ 2 * G ^ 2 = (B * G) ^ 2 := by ring
      _ = B ^ 2 * D := hpoly

end SquarefreeUFDHelpers

section WangTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- If `(F₁, F₂)` is a planar Keller pair over `K` and `G² = H(F₁, F₂)` in `K[x, y]`, then
`G ∈ K[F₁, F₂]`. -/
theorem exists_aeval_of_sq_eq_aeval {F₁ F₂ G H : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂)
    (hsq : G ^ 2 = MvPolynomial.aeval ![F₁, F₂] H) :
    ∃ S : MvPolynomial (Fin 2) K, G = MvPolynomial.aeval ![F₁, F₂] S := by
  induction hn : H.totalDegree using Nat.strong_induction_on generalizing G H with
  | h n ih =>
    by_cases hH0 : H = 0
    · subst hH0
      simp only [map_zero, sq_eq_zero_iff] at hsq
      exact ⟨0, by simp [hsq]⟩
    by_cases hHu : IsUnit H
    · rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hHu
      rcases hHu with ⟨c, _, hHc⟩
      rw [hHc, MvPolynomial.aeval_C] at hsq
      have hG_ne : G ≠ 0 := by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
        have hc0 : c = 0 :=
          (RingHom.injective (algebraMap K (MvPolynomial (Fin 2) K)))
            (hsq.symm.trans (map_zero _).symm)
        exact hH0 (by rw [hHc, hc0, map_zero])
      have htd : (G ^ 2).totalDegree = 0 := by
        rw [hsq, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
      have htdG : G.totalDegree = 0 := by
        have h2 : (G * G).totalDegree = G.totalDegree + G.totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain hG_ne hG_ne
        rw [← sq, htd] at h2
        omega
      refine ⟨MvPolynomial.C (G.coeff 0), ?_⟩
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htdG
    · obtain ⟨M, hM_irr, ⟨H₁, rfl⟩⟩ := WfDvdMonoid.exists_irreducible_factor hHu hH0
      have hM_ne : M ≠ 0 := hM_irr.ne_zero
      have hH₁_ne : H₁ ≠ 0 := right_ne_zero_of_mul hH0
      have ⟨hM_sqfree, hM_nonunit⟩ := squarefree_aeval_of_irreducible hKeller hM_irr
      have hMev_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
        hM_ne (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
      rw [map_mul] at hsq
      have hM_dvd_G : MvPolynomial.aeval ![F₁, F₂] M ∣ G :=
        dvd_of_squarefree_of_dvd_sq hM_sqfree ⟨MvPolynomial.aeval ![F₁, F₂] H₁, hsq⟩
      rcases hM_dvd_G with ⟨G₁, rfl⟩
      have hEq₁ : MvPolynomial.aeval ![F₁, F₂] M * G₁ ^ 2 = MvPolynomial.aeval ![F₁, F₂] H₁ := by
        apply mul_left_cancel₀ hMev_ne
        calc MvPolynomial.aeval ![F₁, F₂] M * (MvPolynomial.aeval ![F₁, F₂] M * G₁ ^ 2)
            = (MvPolynomial.aeval ![F₁, F₂] M * G₁) ^ 2 := by ring
          _ = MvPolynomial.aeval ![F₁, F₂] M * MvPolynomial.aeval ![F₁, F₂] H₁ := hsq
      have hM_dvd_H₁ : M ∣ H₁ := by
        by_contra hndvd
        have hrel : IsRelPrime M H₁ := (Irreducible.isRelPrime_iff_not_dvd hM_irr).mpr hndvd
        have hrel_ev := isRelPrime_aeval_of_isPlanarKellerPair hKeller hrel
        exact hM_nonunit (hrel_ev dvd_rfl ⟨G₁ ^ 2, hEq₁.symm⟩)
      rcases hM_dvd_H₁ with ⟨H₂, rfl⟩
      have hH₂_ne : H₂ ≠ 0 := right_ne_zero_of_mul hH₁_ne
      rw [map_mul] at hEq₁
      have hsq₂ : G₁ ^ 2 = MvPolynomial.aeval ![F₁, F₂] H₂ :=
        mul_left_cancel₀ hMev_ne hEq₁
      have hM_td : 0 < M.totalDegree := totalDegree_pos_of_not_isUnit hM_ne hM_irr.not_isUnit
      have htd₁ := MvPolynomial.totalDegree_mul_of_isDomain hM_ne hH₁_ne
      have htd₂ := MvPolynomial.totalDegree_mul_of_isDomain hM_ne hH₂_ne
      obtain ⟨S₂, rfl⟩ := ih H₂.totalDegree (by omega) hsq₂ rfl
      exact ⟨M * S₂, by rw [map_mul]⟩

/-- The rational function subfield `K(F₁, F₂) ⊆ K(x, y)` generated by the image of `K[F₁, F₂]`
inside `FractionRing (MvPolynomial (Fin 2) K)`. -/
noncomputable def kellerSubfield (F₁ F₂ : MvPolynomial (Fin 2) K) :
    Subfield (FractionRing (MvPolynomial (Fin 2) K)) :=
  Subfield.closure
    (Set.range fun P : MvPolynomial (Fin 2) K =>
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] P))

/-- Every element of `kellerSubfield F₁ F₂` is a ratio `P(F₁, F₂) / Q(F₁, F₂)` (`Q ≠ 0`). -/
theorem mem_kellerSubfield_iff {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂)
    (z : FractionRing (MvPolynomial (Fin 2) K)) :
    z ∈ kellerSubfield F₁ F₂ ↔
      ∃ P Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧
        z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (MvPolynomial.aeval ![F₁, F₂] P) /
            algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (MvPolynomial.aeval ![F₁, F₂] Q) := by
  let ev : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) :=
    (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))).comp
      (MvPolynomial.aeval ![F₁, F₂]).toRingHom
  have hev_apply : ∀ P : MvPolynomial (Fin 2) K,
      ev P = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] P) := fun _ => rfl
  have hev_ne : ∀ {Q : MvPolynomial (Fin 2) K}, Q ≠ 0 → ev Q ≠ 0 := by
    intro Q hQ h0
    rw [hev_apply] at h0
    have h1 : MvPolynomial.aeval ![F₁, F₂] Q = 0 :=
      (IsFractionRing.to_map_eq_zero_iff).mp h0
    exact hQ (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h1))
  let S : Subfield (FractionRing (MvPolynomial (Fin 2) K)) :=
    { carrier := {w | ∃ P Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ w = ev P / ev Q}
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [map_mul]
        exact div_mul_div_comm _ _ _ _
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [div_add_div _ _ (hev_ne hQ₁) (hev_ne hQ₂), map_add, map_mul, map_mul, map_mul]
        ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        refine ⟨-P, Q, hQ, ?_⟩
        simp [neg_div]
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP
          refine ⟨0, 1, one_ne_zero, by simp⟩
        · refine ⟨Q, P, hP, inv_div _ _⟩ }
  have hEqS : kellerSubfield F₁ F₂ = S := by
    apply le_antisymm
    · unfold kellerSubfield
      rw [Subfield.closure_le]
      rintro _ ⟨P, rfl⟩
      exact ⟨P, 1, one_ne_zero, by rw [hev_apply, map_one, div_one]⟩
    · rintro _ ⟨P, Q, hQ, rfl⟩
      exact div_mem
        (Subfield.subset_closure ⟨P, (hev_apply P).symm⟩)
        (Subfield.subset_closure ⟨Q, (hev_apply Q).symm⟩)
  rw [hEqS]
  rfl

/-- **Quadratic Radical Closure of `K(F₁, F₂)` in `K(x, y)`**:
if `g₀² ∈ K(F₁, F₂)`, then `g₀ ∈ K(F₁, F₂)`. -/
theorem sq_mem_kellerSubfield_imp_mem {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂)
    {g₀ : FractionRing (MvPolynomial (Fin 2) K)}
    (hsq : g₀ ^ 2 ∈ kellerSubfield F₁ F₂) :
    g₀ ∈ kellerSubfield F₁ F₂ := by
  rw [mem_kellerSubfield_iff hKeller] at hsq ⊢
  rcases hsq with ⟨P, Q, hQ_ne, hEq⟩
  have hQev_ne : MvPolynomial.aeval ![F₁, F₂] Q ≠ 0 := fun h0 =>
    hQ_ne (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
  have hQF_ne :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![F₁, F₂] Q) ≠ 0 := fun h0 =>
    hQev_ne ((IsFractionRing.to_map_eq_zero_iff).mp h0)
  have hprod_sq :
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.aeval ![F₁, F₂] Q) * g₀) ^ 2 =
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.aeval ![F₁, F₂] (P * Q)) := by
    rw [mul_pow, hEq, map_mul, map_mul]
    calc (algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q)) ^ 2 *
          (algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] P) /
            algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q))
        = (algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q) *
            (algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] P) /
              algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q))) *
            algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q) := by ring
      _ = algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] P) *
            algebraMap _ _ (MvPolynomial.aeval ![F₁, F₂] Q) := by
          rw [mul_div_cancel₀ _ hQF_ne]
  obtain ⟨G, hG_eq, hG_sq⟩ := exists_mvPoly_of_sq_eq_algebraMap hprod_sq
  obtain ⟨S, rfl⟩ := exists_aeval_of_sq_eq_aeval hKeller hG_sq
  refine ⟨S, Q, hQ_ne, ?_⟩
  rw [← hG_eq, mul_div_cancel_left₀ _ hQF_ne]

/-- **Wang's Quadratic Planar Jacobian Conjecture Theorem (1980)**:
for every planar Keller pair `(F₁, F₂)` over a characteristic-zero field `K`, the function-field
degree `[K(x, y) : K(F₁, F₂)]` is never equal to `2`. -/
theorem wang_quadratic_jacobian_theorem_1980 {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂) :
    Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≠ 2 := by
  intro hfin2
  have hfin_mod :
      Module.Finite (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) :=
    Module.finite_of_finrank_pos (by omega)
  have hnot_bij :
      ¬ Function.Bijective
          (algebraMap (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K))) := by
    intro hbij
    have h1 : Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) = 1 :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mpr hbij
    omega
  have hnot_surj :
      ¬ Function.Surjective
          (algebraMap (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K))) :=
    fun hsurj => hnot_bij ⟨(algebraMap (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K))).injective, hsurj⟩
  obtain ⟨y₀, hy₀⟩ :
      ∃ y₀ : FractionRing (MvPolynomial (Fin 2) K), y₀ ∉ kellerSubfield F₁ F₂ := by
    by_contra hall
    push Not at hall
    exact hnot_surj fun z => ⟨⟨z, hall z⟩, rfl⟩
  let v : Fin 3 → FractionRing (MvPolynomial (Fin 2) K) := ![1, y₀, y₀ ^ 2]
  have hdep : ¬ LinearIndependent (kellerSubfield F₁ F₂) v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hc_sum, i₀, hi₀⟩
  have hsum : (c 0 : FractionRing (MvPolynomial (Fin 2) K)) * 1 +
      (c 1 : FractionRing (MvPolynomial (Fin 2) K)) * y₀ +
      (c 2 : FractionRing (MvPolynomial (Fin 2) K)) * y₀ ^ 2 = 0 := by
    rw [Fin.sum_univ_three] at hc_sum
    exact hc_sum
  have hc2_ne : c 2 ≠ 0 := by
    intro hc2
    rw [hc2] at hsum
    simp only [Subfield.coe_zero, zero_mul, add_zero, mul_one] at hsum
    by_cases hc1 : c 1 = 0
    · rw [hc1] at hsum
      simp only [Subfield.coe_zero, zero_mul, add_zero] at hsum
      have hc0 : c 0 = 0 := Subtype.ext hsum
      fin_cases i₀
      · exact hi₀ hc0
      · exact hi₀ hc1
      · exact hi₀ hc2
    · have hy₀_mem : y₀ ∈ kellerSubfield F₁ F₂ := by
        have hc1K_ne : (c 1 : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 :=
          fun h0 => hc1 (Subtype.ext h0)
        have hEq : y₀ = ((-(c 0) / c 1 : kellerSubfield F₁ F₂) :
            FractionRing (MvPolynomial (Fin 2) K)) := by
          apply mul_left_cancel₀ hc1K_ne
          push_cast
          rw [mul_div_cancel₀ _ hc1K_ne]
          linear_combination hsum
        rw [hEq]
        exact Subtype.prop _
      exact hy₀ hy₀_mem
  have hc2K_ne : (c 2 : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 :=
    fun h0 => hc2_ne (Subtype.ext h0)
  have htwo_ne : (2 : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 := two_ne_zero
  let shift : kellerSubfield F₁ F₂ := c 1 / ((1 + 1) * c 2)
  have hshift_coe : (shift : FractionRing (MvPolynomial (Fin 2) K)) =
      (c 1 : FractionRing (MvPolynomial (Fin 2) K)) /
        (2 * (c 2 : FractionRing (MvPolynomial (Fin 2) K))) := by
    dsimp [shift]
    norm_num
  have hsq_mem : (y₀ + (shift : FractionRing (MvPolynomial (Fin 2) K))) ^ 2 ∈
      kellerSubfield F₁ F₂ := by
    let rhs : kellerSubfield F₁ F₂ :=
      (c 1 ^ 2 - (1 + 1 + 1 + 1) * c 2 * c 0) / ((1 + 1 + 1 + 1) * c 2 ^ 2)
    have hrhs_coe : (rhs : FractionRing (MvPolynomial (Fin 2) K)) =
        ((c 1 : FractionRing (MvPolynomial (Fin 2) K)) ^ 2 -
          4 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)) *
            (c 0 : FractionRing (MvPolynomial (Fin 2) K))) /
          (4 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)) ^ 2) := by
      dsimp [rhs]
      norm_num
    have hEq : (y₀ + (shift : FractionRing (MvPolynomial (Fin 2) K))) ^ 2 =
        (rhs : FractionRing (MvPolynomial (Fin 2) K)) := by
      rw [hshift_coe, hrhs_coe]
      have h4 : (4 : FractionRing (MvPolynomial (Fin 2) K)) *
          (c 2 : FractionRing (MvPolynomial (Fin 2) K)) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hc2K_ne)
      have h2c : (2 : FractionRing (MvPolynomial (Fin 2) K)) *
          (c 2 : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 :=
        mul_ne_zero htwo_ne hc2K_ne
      apply mul_left_cancel₀ h4
      rw [mul_div_cancel₀ _ h4]
      calc 4 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)) ^ 2 *
            (y₀ + (c 1 : FractionRing (MvPolynomial (Fin 2) K)) /
              (2 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)))) ^ 2
          = ((2 * (c 2 : FractionRing (MvPolynomial (Fin 2) K))) *
              (y₀ + (c 1 : FractionRing (MvPolynomial (Fin 2) K)) /
                (2 * (c 2 : FractionRing (MvPolynomial (Fin 2) K))))) ^ 2 := by ring
        _ = (2 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)) * y₀ +
              (c 1 : FractionRing (MvPolynomial (Fin 2) K))) ^ 2 := by
            rw [mul_add, mul_div_cancel₀ _ h2c]
        _ = (c 1 : FractionRing (MvPolynomial (Fin 2) K)) ^ 2 -
              4 * (c 2 : FractionRing (MvPolynomial (Fin 2) K)) *
                (c 0 : FractionRing (MvPolynomial (Fin 2) K)) := by
            linear_combination (4 * (c 2 : FractionRing (MvPolynomial (Fin 2) K))) * hsum
    rw [hEq]
    exact rhs.2
  have hmem : y₀ + (shift : FractionRing (MvPolynomial (Fin 2) K)) ∈ kellerSubfield F₁ F₂ :=
    sq_mem_kellerSubfield_imp_mem hKeller hsq_mem
  have hy₀_in : y₀ ∈ kellerSubfield F₁ F₂ := by
    have : y₀ = (y₀ + (shift : FractionRing (MvPolynomial (Fin 2) K))) -
        (shift : FractionRing (MvPolynomial (Fin 2) K)) := by ring
    rw [this]
    exact sub_mem hmem shift.2
  exact hy₀ hy₀_in

/-- Any planar Keller pair `(F₁, F₂)` with `1 ≤ [K(x, y) : K(F₁, F₂)] ≤ 2` is a polynomial
automorphism of `𝔸²_K` (`Algebra.adjoin K {F₁, F₂} = ⊤`). -/
theorem keller_automorphism_of_finrank_le_two {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂)
    (hpos : 1 ≤ Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)))
    (hle : Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) ≤ 2) :
    Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) = ⊤ := by
  have hne2 := wang_quadratic_jacobian_theorem_1980 hKeller
  have hfin1 : Module.finrank (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K)) = 1 :=
    by omega
  have hbij : Function.Bijective
      (algebraMap (kellerSubfield F₁ F₂) (FractionRing (MvPolynomial (Fin 2) K))) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hfin1
  have hcoord : ∀ i : Fin 2, ∃ P Q : MvPolynomial (Fin 2) K,
      Q ≠ 0 ∧ MvPolynomial.aeval ![F₁, F₂] Q * X i = MvPolynomial.aeval ![F₁, F₂] P := by
    intro i
    obtain ⟨⟨z, hz⟩, hz_eq⟩ :=
      hbij.2 (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X i))
    change z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X i)
      at hz_eq
    subst hz_eq
    rw [mem_kellerSubfield_iff hKeller] at hz
    rcases hz with ⟨P, Q, hQ, hdiv⟩
    have hQev_ne : MvPolynomial.aeval ![F₁, F₂] Q ≠ 0 := fun h0 =>
      hQ (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
    have hQF_ne :
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.aeval ![F₁, F₂] Q) ≠ 0 := fun h0 =>
      hQev_ne ((IsFractionRing.to_map_eq_zero_iff).mp h0)
    refine ⟨P, Q, hQ, ?_⟩
    apply IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) K))
    rw [map_mul, mul_comm]
    exact (eq_div_iff hQF_ne).mp hdiv
  exact keller_birational_theorem_1939 hKeller (hcoord 0) (hcoord 1)

end WangTheorem

end TruthMines.PlanarJacobianCremona
