module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentCentralTheorem
public import TruthMines.Results.JacobianConjecture.Statement


/-!
# Applications and sharpness of Laurent Joseph and central theorems

The shared Laurent central theorem is in Core, as are the homogeneous
Joseph divisibility theorem and the general Keller independence arguments.
This package retains the negative-weight sharpness witness, its direct ordinary
polynomial specialization, the particular esquina(3) direction obstruction
and the previously established companion endpoint facts.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

open scoped Classical
open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

/-! ### Sharpness of homogeneous Joseph's positivity hypothesis -/

section HomogeneousJoseph

variable {K : Type*} [Field K] [CharZero K]

/-- **Sharpness of `v_{ρ,σ}(B) > 0` in Homogeneous Joseph Lemma 2.2**: at `(ρ, σ) = (1, 1)`
(`gcd(1, 1) = 1`, `ρ + σ = 2 > 0`), there exist nonzero `(1, 1)`-homogeneous Laurent polynomials
`A, B ∈ L^{(1)}` of negative weight `v_{1,1}(A) = v_{1,1}(B) = -1 < 0` satisfying `[A, B] ≠ 0`
and `[[A, B], B] = 0`, yet `[A, B]` does **not** divide `A * B` in `L^{(1)}`. -/
theorem joseph_lemma_fails_for_negative_weight :
    ∃ A B : LaurentPolyY K,
      A ≠ 0 ∧ B ≠ 0 ∧
      IsWeightedHomog 1 1 (-1) A ∧
      IsWeightedHomog 1 1 (-1) B ∧
      laurentBracket A B ≠ 0 ∧
      laurentBracket (laurentBracket A B) B = 0 ∧
      ¬ (laurentBracket A B ∣ A * B) := by
  let B : LaurentPolyY K := monom (-1) 0 1 + monom (-2) 1 1
  let A : LaurentPolyY K := monom 3 0 1 * B ^ 4 - B
  have hB_hom : IsWeightedHomog 1 1 (-1) B := by
    refine isWeightedHomog_add ?_ ?_
    · simpa [weight] using isWeightedHomog_monom (K := K) 1 1 (-1) 0 1
    · simpa [weight] using isWeightedHomog_monom (K := K) 1 1 (-2) 1 1
  have hB4_hom : IsWeightedHomog 1 1 (-4) (B ^ 4) := by
    have h2 : IsWeightedHomog 1 1 (-2) (B * B) := by
      simpa using isWeightedHomog_mul hB_hom hB_hom
    have h4 : IsWeightedHomog 1 1 (-4) ((B * B) * (B * B)) := by
      simpa using isWeightedHomog_mul h2 h2
    simpa [pow_succ, pow_zero, mul_assoc] using h4
  have hA_hom : IsWeightedHomog 1 1 (-1) A := by
    refine isWeightedHomog_sub ?_ hB_hom
    have hm3 : IsWeightedHomog 1 1 3 (monom 3 0 (1 : K)) := by
      simpa [weight] using isWeightedHomog_monom (K := K) 1 1 3 0 1
    simpa using isWeightedHomog_mul hm3 hB4_hom
  have hdehom_B : dehomX B = 1 + Polynomial.X := by
    dsimp [B]
    rw [map_add, dehomX_monom, dehomX_monom, Polynomial.monomial_one_one_eq_X]
    rfl
  have hdehom_A : dehomX A = (1 + Polynomial.X) ^ 4 - (1 + Polynomial.X) := by
    dsimp [A]
    rw [map_sub, map_mul, map_pow, dehomX_monom, hdehom_B]
    change 1 * (1 + Polynomial.X) ^ 4 - (1 + Polynomial.X) = _
    rw [one_mul]
  have hB_ne : B ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.eval 0) (h0 ▸ hdehom_B)
    simp at this
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.eval 1) (h0 ▸ hdehom_A)
    norm_num at this
  have hbr_X3_B : laurentBracket (monom 3 0 (1 : K)) B = C 3 := by
    dsimp [B]
    rw [laurentBracket_add_right, laurentBracket_monom, laurentBracket_monom]
    simp only [and_self, ↓reduceIte, zero_add]
    rw [C_eq_monom]
    have hi : (3 : ℤ) + -2 - 1 = 0 := by norm_num
    rw [hi]; norm_num
  have hAB : laurentBracket A B = C 3 * B ^ 4 := by
    dsimp [A]
    rw [laurentBracket_sub_left, laurentBracket_self, sub_zero, laurentBracket_mul_left,
      laurentBracket_pow_left, laurentBracket_self, hbr_X3_B]
    ring
  have hAB_ne : laurentBracket A B ≠ 0 := by
    rw [hAB]
    have hC3 : (C (3 : K)) ≠ 0 := by
      intro h0
      have := congrArg (fun R : LaurentPolyY K => R.coeff (0, 0)) h0
      simp [C_eq_monom] at this
    exact mul_ne_zero hC3 (pow_ne_zero 4 hB_ne)
  have hABB : laurentBracket (laurentBracket A B) B = 0 := by
    rw [hAB, laurentBracket_C_mul_left, laurentBracket_pow_left, laurentBracket_self,
      mul_zero, mul_zero]
  have hnot_dvd : ¬ (laurentBracket A B ∣ A * B) := by
    rintro ⟨Q, hQ⟩
    have hd := congrArg dehomX hQ
    rw [map_mul, map_mul, hAB, map_mul, dehomX_C, map_pow, hdehom_B, hdehom_A] at hd
    let u : Polynomial K := 1 + Polynomial.X
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 (by
      intro h0
      have := congrArg (fun p : Polynomial K => p.eval 0) h0
      simp [u] at this)
    have hfactor : u ^ 2 * (u ^ 3 - 1) = u ^ 2 * (Polynomial.C 3 * u ^ 2 * dehomX Q) := by
      dsimp [u]
      linear_combination hd
    have hcanc := mul_left_cancel₀ hu2_ne hfactor
    have hev := congrArg (fun p : Polynomial K => p.eval (-1)) hcanc
    simp [u] at hev
  exact ⟨A, B, hA_ne, hB_ne, hA_hom, hB_hom, hAB_ne, hABB, hnot_dvd⟩

end HomogeneousJoseph

/-! ### Polynomial-ring specialization and the direction obstruction -/

section CentralTheoremAndEsquina3

variable {K : Type*} [Field K] [CharZero K]

/-! ### Direct Polynomial-Ring Specialization (`MvPolynomial (Fin 2) K`, Discharging `Central26`) -/

/-- Weighted `(ρ, σ)`-degree on `MvPolynomial (Fin 2) K`. -/
noncomputable def polyVWeight (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : ℤ :=
  vWeight ρ σ (ofPoly P)

/-- `(ρ, σ)`-leading form on `MvPolynomial (Fin 2) K`. -/
noncomputable def polyLeadForm (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  toPoly (leadForm ρ σ (ofPoly P))

/-- `(ρ, σ)`-homogeneity of weight `d` on `MvPolynomial (Fin 2) K`. -/
def PolyIsWeightedHomog (ρ σ d : ℤ) (P : MvPolynomial (Fin 2) K) : Prop :=
  ∀ m ∈ P.support, ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = d

/-- Cross-product face endpoints on `MvPolynomial (Fin 2) K`. -/
def PolyFaceEndpoints (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) (st en : ℤ × ℤ) : Prop :=
  IsFaceEndpoints ρ σ (ofPoly P) st en

omit [CharZero K] in
theorem ofPoly_polyLeadForm (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) :
    ofPoly (polyLeadForm ρ σ P) = leadForm ρ σ (ofPoly P) := by
  unfold polyLeadForm
  apply ofPoly_toPoly_of_isPolynomialSupport
  intro p hp
  have hc := Finsupp.mem_support_iff.mp hp
  rw [coeff_leadForm] at hc
  exact isPolynomialSupport_ofPoly P p
    (Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0]))

omit [CharZero K] in
theorem polyIsWeightedHomog_iff (ρ σ d : ℤ) (P : MvPolynomial (Fin 2) K) :
    PolyIsWeightedHomog ρ σ d P ↔ IsWeightedHomog ρ σ d (ofPoly P) := by
  constructor
  · intro h p hp
    have hp0 : 0 ≤ p.1 := isPolynomialSupport_ofPoly P p hp
    have hpc : (ofPoly P).coeff ((p.1.toNat : ℤ), p.2) ≠ 0 := by
      have hcast : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg hp0
      rw [hcast]
      exact Finsupp.mem_support_iff.mp hp
    rw [coeff_ofPoly_nat] at hpc
    have hm : xyExp p.1.toNat p.2 ∈ P.support := MvPolynomial.mem_support_iff.mpr hpc
    have hw := h _ hm
    simp only [xyExp_zero, xyExp_one] at hw
    have hcast : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg hp0
    unfold weight
    rw [← hcast]
    exact hw
  · intro h m hm
    have hmc : coeffXY P (m 0) (m 1) ≠ 0 := by
      unfold coeffXY
      have hd : xyExp (m 0) (m 1) = m := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [hd]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [← coeff_ofPoly_nat] at hmc
    exact h ((m 0 : ℤ), m 1) (Finsupp.mem_support_iff.mpr hmc)

/-- **Unconditional `[GGV1]` Theorem 2.6 (`\label{central}`) in `MvPolynomial (Fin 2) K`**
(discharging McCrary's open Wave 34–35 target `Central26` across all `(ρ, σ) ∈ 𝔙_{>0}`):
for any characteristic-zero field `K`, `gcd(ρ, σ) = 1`, `0 < ρ + σ`, `0 < polyVWeight ρ σ P`, and
`jacobianBracket P Q = C c` (`c ≠ 0`), there exist `G₀ ∈ K[P, Q] \ {0}` and a nonzero
`(ρ, σ)`-homogeneous polynomial `F ∈ K[x, y]` of weight `ρ + σ` satisfying
`[F, ℓ(P)] = ℓ(P)`, `[ℓ(G₀), ℓ(P)] * F = ℓ(G₀) * ℓ(P)`, the endpoint alignment dichotomy, and
`st(P).1 ≠ st(P).2 ∧ en(P).1 ≠ en(P).2` (which coincides with `y`-extremal `StEn` whenever
`ρ > 0`). -/
theorem polynomial_central_theorem {ρ σ : ℤ} (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ)
    {P Q : MvPolynomial (Fin 2) K} (hvP : 0 < polyVWeight ρ σ P)
    {c : K} (hc : c ≠ 0) (hPQ : jacobianBracket P Q = MvPolynomial.C c) :
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)),
      G₀ ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) K,
        F ≠ 0 ∧
        PolyIsWeightedHomog ρ σ (ρ + σ) F ∧
        jacobianBracket F (polyLeadForm ρ σ P) = polyLeadForm ρ σ P ∧
        jacobianBracket (polyLeadForm ρ σ G₀) (polyLeadForm ρ σ P) * F =
          polyLeadForm ρ σ G₀ * polyLeadForm ρ σ P ∧
        (∀ stP enP : ℤ × ℤ, PolyFaceEndpoints ρ σ P stP enP →
          stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2) := by
  have hPQ_L : laurentBracket (ofPoly P) (ofPoly Q) = C c := by
    rw [← ofPoly_jacobianBracket, hPQ, ofPoly_C]
  obtain ⟨H₀, hG₀L_ne, hG₀L_nc, hG₀L_comm2, -⟩ :=
    laurent_joseph_commutator_lemma hgcd hc hPQ_L (by unfold polyVWeight at hvP; omega)
  have hof_aeval : ∀ H : MvPolynomial (Fin 2) K,
      ofPoly (MvPolynomial.aeval ![P, Q] H) = evalPQ (ofPoly P) (ofPoly Q) H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, evalPQ_C]
      exact ofPoly_C r
    | add A B ihA ihB =>
      rw [map_add, map_add, map_add, ihA, ihB]
    | mul_X A i ihA =>
      rw [map_mul, map_mul, map_mul, ihA]
      fin_cases i
      · dsimp; rw [MvPolynomial.aeval_X, evalPQ_X_zero]; rfl
      · dsimp; rw [MvPolynomial.aeval_X, evalPQ_X_one]; rfl
  have hadj_aeval : ∀ H : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![P, Q] H ∈
        Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ r
    | add A B ihA ihB =>
      rw [map_add]; exact Subalgebra.add_mem _ ihA ihB
    | mul_X A i ihA =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ ihA ?_
      fin_cases i
      · dsimp; rw [MvPolynomial.aeval_X]; exact Algebra.subset_adjoin (by simp)
      · dsimp; rw [MvPolynomial.aeval_X]; exact Algebra.subset_adjoin (by simp)
  let G₀ : MvPolynomial (Fin 2) K := MvPolynomial.aeval ![P, Q] H₀
  have hof_G₀ : ofPoly G₀ = evalPQ (ofPoly P) (ofPoly Q) H₀ := hof_aeval H₀
  have hG₀_adj : G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)) := hadj_aeval H₀
  have hG₀_ne : G₀ ≠ 0 := fun h0 => hG₀L_ne (by rw [← hof_G₀, h0, map_zero])
  have hP_ne : ofPoly P ≠ 0 := by
    intro h0; unfold polyVWeight at hvP; rw [h0] at hvP; unfold vWeight at hvP; simp at hvP
  obtain ⟨FL, hFL_ne, hFL_hom, hDF_L, hFP_L, hFL_poly⟩ :=
    laurent_homogeneous_joseph_lemma hgcd hsum hvP
      (leadForm_ne_zero ρ σ hG₀L_ne) (leadForm_ne_zero ρ σ hP_ne)
      (leadForm_isWeightedHomog ρ σ _) (leadForm_isWeightedHomog ρ σ _)
      hG₀L_nc hG₀L_comm2
  have hFL_supp : IsPolynomialSupport FL := by
    apply hFL_poly
    · intro p hp
      have hcL := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm, ← hof_G₀] at hcL
      exact isPolynomialSupport_ofPoly G₀ p
        (Finsupp.mem_support_iff.mpr fun h0 => hcL (by simp [h0]))
    · intro p hp
      have hcL := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm] at hcL
      exact isPolynomialSupport_ofPoly P p
        (Finsupp.mem_support_iff.mpr fun h0 => hcL (by simp [h0]))
  let F : MvPolynomial (Fin 2) K := toPoly FL
  have hof_F : ofPoly F = FL := ofPoly_toPoly_of_isPolynomialSupport hFL_supp
  have hF_ne : F ≠ 0 := fun h0 => hFL_ne (by rw [← hof_F, h0, map_zero])
  have hF_hom : PolyIsWeightedHomog ρ σ (ρ + σ) F := by
    rw [polyIsWeightedHomog_iff, hof_F]; exact hFL_hom
  have hFP : jacobianBracket F (polyLeadForm ρ σ P) = polyLeadForm ρ σ P := by
    apply ofPoly_injective
    rw [ofPoly_jacobianBracket, hof_F, ofPoly_polyLeadForm, hFP_L]
  have hDF : jacobianBracket (polyLeadForm ρ σ G₀) (polyLeadForm ρ σ P) * F =
      polyLeadForm ρ σ G₀ * polyLeadForm ρ σ P := by
    apply ofPoly_injective
    rw [map_mul, map_mul, ofPoly_jacobianBracket, ofPoly_polyLeadForm, ofPoly_polyLeadForm,
      hof_G₀, hof_F, hDF_L]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hitem4, -⟩ :=
    laurent_central_theorem hgcd hsum hvP hc hPQ_L
  exact ⟨G₀, hG₀_adj, hG₀_ne, F, hF_ne, hF_hom, hFP, hDF, hitem4⟩

/-! ### Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) Direction Determination -/

/-- **Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination**:
for any Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in `L^{(1)} = K[x^{±1}, y]`, any integer
`m ≥ 1`, and any `(a', b') ∈ ℤ × ℤ` satisfying the aligned-case bounds `0 ≤ b' < 3`,
`0 < 8 * b' - 3 * a'`, and `4 * b' - a' < 4`, if `(ρ₂, σ₂) = primDir (8 - a', 3 - b')` is the
outward face direction of `P` with endpoints `st_{ρ₂,σ₂}(P) = (8 m, 3 m)` and
`en_{ρ₂,σ₂}(P) = (m a', m b')`, then `(a', b') ∈ {(5, 2), (2, 1), (-1, 0)}` and
`(ρ₂, σ₂) = (-1, 3)` — with **zero** carried `central` or non-monomial premises. -/
theorem esquina3_direction_unconditional {P Q : LaurentPolyY K} {c : K} (hc : c ≠ 0)
    (hPQ : laurentBracket P Q = C c)
    {m a' b' : ℤ} (hm : 1 ≤ m) (hb0 : 0 ≤ b') (hb3 : b' < 3)
    (h1 : 0 < 8 * b' - 3 * a') (h2 : 4 * b' - a' < 4)
    (hendP : IsFaceEndpoints (primDir (8 - a', 3 - b')).1 (primDir (8 - a', 3 - b')).2
      P (8 * m, 3 * m) (m * a', m * b')) :
    (a' = 5 ∧ b' = 2 ∨ a' = 2 ∧ b' = 1 ∨ a' = -1 ∧ b' = 0) ∧
      primDir (8 - a', 3 - b') = (-1, 3) := by
  have hb_cases : b' = 2 ∨ b' = 1 ∨ b' = 0 := by omega
  rcases hb_cases with rfl | rfl | rfl
  · have ha5 : a' = 5 := by omega
    subst ha5
    exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
  · have ha_12 : a' = 1 ∨ a' = 2 := by omega
    rcases ha_12 with rfl | rfl
    · -- Exclude `(a', b') = (1, 1)` via Theorem 2.6(4) at `(ρ₂, σ₂) = (-2, 7)`.
      exfalso
      have hdir : primDir (8 - 1, 3 - 1) = (-2, 7) := by decide
      rw [hdir] at hendP
      rcases hendP with ⟨aP, haP, hstP, bP, hbP, henP, hbndP⟩
      have hvP_eq : vWeight (-2) 7 P = 5 * m := by
        have hw := leadForm_isWeightedHomog (-2) 7 P bP hbP
        unfold weight at hw
        have hb1 : bP.1 = m * 1 := (Prod.mk.inj henP).1
        have hb2 : (bP.2 : ℤ) = m * 1 := (Prod.mk.inj henP).2
        linarith
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hitem4, -⟩ :=
        laurent_central_theorem (ρ := -2) (σ := 7) (by decide) (by decide)
          (by linarith : 0 < vWeight (-2) 7 P) hc hPQ
      have hnot_diag := hitem4 (8 * m, 3 * m) (m * 1, m * 1)
        ⟨aP, haP, hstP, bP, hbP, henP, hbndP⟩
      exact hnot_diag.2 rfl
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
  · have ha_cases : a' = -1 ∨ a' = -2 ∨ a' = -3 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩
    · -- Exclude `(a', b') = (-2, 0)` via Theorem 2.6(2)(3) + Remark 2.5 at `(ρ₂, σ₂) = (-3, 10)`.
      exfalso
      have hdir : primDir (8 - -2, 3 - 0) = (-3, 10) := by decide
      rw [hdir] at hendP
      have hvP_pos : 0 < vWeight (-3) 10 P := by
        rcases hendP with ⟨aP, haP, hstP, -⟩
        have hw := leadForm_isWeightedHomog (-3) 10 P aP haP
        unfold weight at hw
        have ha1 : aP.1 = 8 * m := (Prod.mk.inj hstP).1
        have ha2 : (aP.2 : ℤ) = 3 * m := (Prod.mk.inj hstP).2
        linarith
      obtain ⟨_, _, _, F, hF_ne, hF_hom, _, hFP, _, _, hitems23, _, -⟩ :=
        laurent_central_theorem (ρ := -3) (σ := 10) (by decide) (by decide) hvP_pos hc hPQ
      obtain ⟨stF, enF, hendF⟩ := exists_isFaceEndpoints (-3) 10 hF_ne
      have ⟨hdich_st, hdich_en⟩ := hitems23 (8 * m, 3 * m) (m * -2, m * 0) stF enF hendP hendF
      rcases hendF with ⟨aF, haF, hstF_eq, bF, hbF, henF_eq, hbndF⟩
      have hLF : leadForm (-3) 10 F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
      rw [hLF] at haF hbF hbndF
      have hwaF : -3 * stF.1 + 10 * stF.2 = 7 := by
        rw [← hstF_eq]; exact hF_hom aF haF
      have hwbF : -3 * enF.1 + 10 * enF.2 = 7 := by
        rw [← henF_eq]; exact hF_hom bF hbF
      have hstF11 : stF = (1, 1) := by
        rcases hdich_st with hcol | h11
        · exfalso
          unfold CollinearOrigin at hcol
          dsimp only at hcol
          have hcol' : 8 * stF.2 = 3 * stF.1 := by
            apply mul_left_cancel₀ (show m ≠ 0 by omega)
            linear_combination hcol
          omega
        · exact h11
      -- `ℓ_{-3,10}(P)` has endpoints `(8 m, 3 m) ≠ (-2 m, 0)`, so `F` is not a monomial!
      have hendLP : IsFaceEndpoints (-3) 10 (leadForm (-3) 10 P) (8 * m, 3 * m) (m * -2, m * 0) := by
        have hLL : leadForm (-3) 10 (leadForm (-3) 10 P) = leadForm (-3) 10 P :=
          leadForm_eq_self_of_isWeightedHomog (leadForm_isWeightedHomog (-3) 10 P)
        simpa [IsFaceEndpoints, hLL] using hendP
      have hF_nonmon : stF ≠ enF :=
        not_monomial_of_laurentBracket_eq_right (Or.inl (by decide)) (by decide)
          hF_hom (leadForm_isWeightedHomog (-3) 10 P) hFP
          ⟨aF, by rwa [hLF], hstF_eq, bF, by rwa [hLF], henF_eq, by rwa [hLF]⟩
          hendLP (fun heq => by have := (Prod.mk.inj heq).2; omega)
      have henF_ne11 : enF ≠ (1, 1) := fun h => hF_nonmon (hstF11.trans h.symm)
      have hcol_en : CollinearOrigin (m * -2, m * 0) enF := hdich_en.resolve_right henF_ne11
      unfold CollinearOrigin at hcol_en
      dsimp only at hcol_en
      have henF2_0 : enF.2 = 0 := by nlinarith
      rw [henF2_0] at hwbF
      omega
    · -- Exclude `(a', b') = (-3, 0)` via Theorem 2.6(2)(3) + Remark 2.5 at `(ρ₂, σ₂) = (-3, 11)`.
      exfalso
      have hdir : primDir (8 - -3, 3 - 0) = (-3, 11) := by decide
      rw [hdir] at hendP
      have hvP_pos : 0 < vWeight (-3) 11 P := by
        rcases hendP with ⟨aP, haP, hstP, -⟩
        have hw := leadForm_isWeightedHomog (-3) 11 P aP haP
        unfold weight at hw
        have ha1 : aP.1 = 8 * m := (Prod.mk.inj hstP).1
        have ha2 : (aP.2 : ℤ) = 3 * m := (Prod.mk.inj hstP).2
        linarith
      obtain ⟨_, _, _, F, hF_ne, hF_hom, _, hFP, _, _, hitems23, _, -⟩ :=
        laurent_central_theorem (ρ := -3) (σ := 11) (by decide) (by decide) hvP_pos hc hPQ
      obtain ⟨stF, enF, hendF⟩ := exists_isFaceEndpoints (-3) 11 hF_ne
      have ⟨hdich_st, hdich_en⟩ := hitems23 (8 * m, 3 * m) (m * -3, m * 0) stF enF hendP hendF
      rcases hendF with ⟨aF, haF, hstF_eq, bF, hbF, henF_eq, hbndF⟩
      have hLF : leadForm (-3) 11 F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
      rw [hLF] at haF hbF hbndF
      have hwaF : -3 * stF.1 + 11 * stF.2 = 8 := by
        rw [← hstF_eq]; exact hF_hom aF haF
      have hwbF : -3 * enF.1 + 11 * enF.2 = 8 := by
        rw [← henF_eq]; exact hF_hom bF hbF
      have hstF11 : stF = (1, 1) := by
        rcases hdich_st with hcol | h11
        · exfalso
          unfold CollinearOrigin at hcol
          dsimp only at hcol
          have hcol' : 8 * stF.2 = 3 * stF.1 := by
            apply mul_left_cancel₀ (show m ≠ 0 by omega)
            linear_combination hcol
          omega
        · exact h11
      have hendLP : IsFaceEndpoints (-3) 11 (leadForm (-3) 11 P) (8 * m, 3 * m) (m * -3, m * 0) := by
        have hLL : leadForm (-3) 11 (leadForm (-3) 11 P) = leadForm (-3) 11 P :=
          leadForm_eq_self_of_isWeightedHomog (leadForm_isWeightedHomog (-3) 11 P)
        simpa [IsFaceEndpoints, hLL] using hendP
      have hF_nonmon : stF ≠ enF :=
        not_monomial_of_laurentBracket_eq_right (Or.inl (by decide)) (by decide)
          hF_hom (leadForm_isWeightedHomog (-3) 11 P) hFP
          ⟨aF, by rwa [hLF], hstF_eq, bF, by rwa [hLF], henF_eq, by rwa [hLF]⟩
          hendLP (fun heq => by have := (Prod.mk.inj heq).2; omega)
      have henF_ne11 : enF ≠ (1, 1) := fun h => hF_nonmon (hstF11.trans h.symm)
      have hcol_en : CollinearOrigin (m * -3, m * 0) enF := hdich_en.resolve_right henF_ne11
      unfold CollinearOrigin at hcol_en
      dsimp only at hcol_en
      have henF2_0 : enF.2 = 0 := by nlinarith
      rw [henF2_0] at hwbF
      omega

end CentralTheoremAndEsquina3


/-! ### Retained companion bracket and endpoint facts

These previously formalized statements retain their original result namespace.
Their present callers do not require them through the generic Core algebra.
-/

namespace LaurentPolyY

open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

section BracketCompanion

variable {K : Type*} [CommRing K]

@[simp]
theorem laurentBracket_one_left (Q : LaurentPolyY K) : laurentBracket 1 Q = 0 :=
  laurentBracket_C_left 1 Q

end BracketCompanion

section FaceEndpoints

variable {K : Type*} [Field K]

/-- Uniqueness of `st_{ρ,σ}(P)` and `en_{ρ,σ}(P)` for **all** `(ρ, σ) ≠ (0, 0)` (including
`(0, 1)` and `(1, 0)`). -/
theorem isFaceEndpoints_unique {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P : LaurentPolyY K} {st₁ en₁ st₂ en₂ : ℤ × ℤ}
    (h₁ : IsFaceEndpoints ρ σ P st₁ en₁) (h₂ : IsFaceEndpoints ρ σ P st₂ en₂) :
    st₁ = st₂ ∧ en₁ = en₂ := by
  rcases h₁ with ⟨a₁, ha₁, rfl, b₁, hb₁, rfl, hbound₁⟩
  rcases h₂ with ⟨a₂, ha₂, rfl, b₂, hb₂, rfl, hbound₂⟩
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hca : cross ρ σ a₁ = cross ρ σ a₂ :=
    le_antisymm (hbound₁ a₂ ha₂).1 (hbound₂ a₁ ha₁).1
  have hcb : cross ρ σ b₁ = cross ρ σ b₂ :=
    le_antisymm (hbound₂ b₁ hb₁).2 (hbound₁ b₂ hb₂).2
  have ha_eq : a₁ = a₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom a₁ ha₁).trans (hhom a₂ ha₂).symm) hca
  have hb_eq : b₁ = b₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom b₁ hb₁).trans (hhom b₂ hb₂).symm) hcb
  rw [ha_eq, hb_eq]
  exact ⟨rfl, rfl⟩

/-- When `ρ > 0`, `[GGV1]`'s cross-product ordering on any `(ρ, σ)`-face coincides identically
with `y`-exponent (`p.2`) ordering. -/
theorem isFaceEndpoints_iff_yExtremal_of_rho_pos {ρ σ : ℤ} (hρ : 0 < ρ)
    (P : LaurentPolyY K) (st en : ℤ × ℤ) :
    IsFaceEndpoints ρ σ P st en ↔
      ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
        (p_st.1, (p_st.2 : ℤ)) = st ∧
        ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
          (p_en.1, (p_en.2 : ℤ)) = en ∧
          ∀ p ∈ (leadForm ρ σ P).coeff.support,
            p_st.2 ≤ p.2 ∧ p.2 ≤ p_en.2 := by
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hcmp : ∀ {p q : ℤ × ℕ}, p ∈ (leadForm ρ σ P).coeff.support →
      q ∈ (leadForm ρ σ P).coeff.support → (cross ρ σ p ≤ cross ρ σ q ↔ p.2 ≤ q.2) := by
    intro p q hp hq
    have hwp := hhom p hp
    have hwq := hhom q hq
    unfold weight at hwp hwq
    unfold cross
    have hid : ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) =
        (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
      linear_combination -σ * (hwq.trans hwp.symm)
    have hpos : 0 < ρ ^ 2 + σ ^ 2 := by
      have : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have : 0 ≤ σ ^ 2 := sq_nonneg σ
      linarith
    constructor
    · intro hle
      have hnonneg : 0 ≤ (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
        rw [← hid]; exact mul_nonneg (le_of_lt hρ) (by linarith)
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by nlinarith
      exact_mod_cast hq2
    · intro hle
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by exact_mod_cast hle
      have hnonneg : 0 ≤ ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) := by
        rw [hid]; exact mul_nonneg (le_of_lt hpos) (by linarith)
      nlinarith
  constructor
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mp (hbnd p hp).1, (hcmp hp hb).mp (hbnd p hp).2⟩⟩
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mpr (hbnd p hp).1, (hcmp hp hb).mpr (hbnd p hp).2⟩⟩


variable [CharZero K]

/-- **`[GGV1]` Proposition 2.3 (`extremosalineados`)**: if `(ρ, σ) ≠ (0, 0)` and
`[ℓ_{ρ,σ}(P), ℓ_{ρ,σ}(Q)] = 0` in characteristic zero, then `st_{ρ,σ}(P) ∼ st_{ρ,σ}(Q)` and
`en_{ρ,σ}(P) ∼ en_{ρ,σ}(Q)`. -/
theorem faceEndpoints_collinear_of_bracket_eq_zero {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P Q : LaurentPolyY K} {stP enP stQ enQ : ℤ × ℤ}
    (hP : IsFaceEndpoints ρ σ P stP enP) (hQ : IsFaceEndpoints ρ σ Q stQ enQ)
    (hbr0 : laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) = 0) :
    CollinearOrigin stP stQ ∧ CollinearOrigin enP enQ := by
  rcases hP with ⟨aP, haP, rfl, bP, hbP, rfl, hbndP⟩
  rcases hQ with ⟨aQ, haQ, rfl, bQ, hbQ, rfl, hbndQ⟩
  have hhomP := leadForm_isWeightedHomog ρ σ P
  have hhomQ := leadForm_isWeightedHomog ρ σ Q
  let LP := leadForm ρ σ P
  let LQ := leadForm ρ σ Q
  have hbr_sum : laurentBracket LP LQ = ∑ p ∈ LP.coeff.support, ∑ q ∈ LQ.coeff.support,
      laurentBracket (monom p.1 p.2 (LP.coeff p)) (monom q.1 q.2 (LQ.coeff q)) := by
    conv_lhs => rw [eq_sum_support LP, eq_sum_support LQ]
    rw [laurentBracket_sum_left]
    refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
  have eval_extremal : ∀ (p₀ q₀ : ℤ × ℕ),
      p₀ ∈ LP.coeff.support → q₀ ∈ LQ.coeff.support →
      (∀ p ∈ LP.coeff.support, ∀ q ∈ LQ.coeff.support,
        cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ → p = p₀ ∧ q = q₀) →
      p₀.1 * (q₀.2 : ℤ) = (p₀.2 : ℤ) * q₀.1 := by
    intro p₀ q₀ hp₀ hq₀ huniq
    by_contra hne
    have hjnot0 : ¬ (p₀.2 = 0 ∧ q₀.2 = 0) := by
      rintro ⟨hp2, hq2⟩; apply hne; simp [hp2, hq2]
    have hcoeff0 : (laurentBracket LP LQ).coeff (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) = 0 := by
      rw [hbr0]; rfl
    rw [hbr_sum, coeff_sum, Finset.sum_eq_single p₀] at hcoeff0
    · rw [coeff_sum, Finset.sum_eq_single q₀] at hcoeff0
      · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, coeff_monom_same] at hcoeff0
        have hdet_ne : ((p₀.1 * (q₀.2 : ℤ) - (p₀.2 : ℤ) * q₀.1 : ℤ) : K) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hne
        have hcP : LP.coeff p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
        have hcQ : LQ.coeff q₀ ≠ 0 := Finsupp.mem_support_iff.mp hq₀
        exact mul_ne_zero hdet_ne (mul_ne_zero hcP hcQ) hcoeff0
      · intro q hq hqq₀
        rw [laurentBracket_monom]
        split_ifs with hj0
        · simp
        · have hne_pt : (p₀.1 + q.1 - 1, p₀.2 + q.2 - 1) ≠
              (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
            intro heq
            have h1 : p₀.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
            have h2 : p₀.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
            have hj12 : 1 ≤ p₀.2 + q.2 := by omega
            have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
            exact hqq₀ (Prod.ext (by omega) (by omega))
          simp [coeff_monom, hne_pt]
      · intro hn; exact absurd hq₀ hn
    · intro p hp hpp₀
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [laurentBracket_monom]
      split_ifs with hj0
      · simp
      · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠
            (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
          intro heq
          have h1 : p.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
          have h2 : p.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
          have hj12 : 1 ≤ p.2 + q.2 := by omega
          have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
          have hsum_eq : p + q = p₀ + q₀ :=
            Prod.ext (show p.1 + q.1 = p₀.1 + q₀.1 by omega)
              (show p.2 + q.2 = p₀.2 + q₀.2 by omega)
          have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ := by
            rw [← cross_add, ← cross_add, hsum_eq]
          exact hpp₀ (huniq p hp q hq hcr).1
        simp [coeff_monom, hne_pt]
    · intro hn; exact absurd hp₀ hn
  refine ⟨eval_extremal aP aQ haP haQ fun p hp q hq hsum => ?_,
    eval_extremal bP bQ hbP hbQ fun p hp q hq hsum => ?_⟩
  · have h1 := (hbndP p hp).1; have h2 := (hbndQ q hq).1
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP aP haP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ aQ haQ).symm) (by linarith)⟩
  · have h1 := (hbndP p hp).2; have h2 := (hbndQ q hq).2
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP bP hbP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ bQ hbQ).symm) (by linarith)⟩

end FaceEndpoints

end LaurentPolyY

end TruthMines.JacobianConjecture
