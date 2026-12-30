module

public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.SupportAndPuiseux
public import TruthMines.Results.JacobianConjecture.DarbouxBands
public import TruthMines.Results.JacobianConjecture.CaseTwoExclusion
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.CoordinateChanges
public import TruthMines.Results.JacobianConjecture.JosephCentralTheorem


/-!
# Polynomial-Laurent GGHV Proposition 4.3 Reduction and Pre-Inversion Laurent Exclusion

Machine-checked Lean 4 formalization at the actual polynomial-Laurent level
`L^{(1)} = K[x^{±1}, y]` (`LaurentPolyY K`) and `K[x, y]` (`MvPolynomial (Fin 2) K`) of the
birational normal-form transformations and reduction steps of Guccione, Guccione, Horruitiner, and
Valqui (`arXiv:2204.14178`, Proposition 4.3, root-corner `(8, 28)` at degree pair `(72, 108)`),
using the shared coordinate changes in Core and closing the polynomial-Laurent layer (`R14`) and carried parallel-edge parameter hypothesis
(`k_ne2`) left unformalized in McCrary's dependency-closure workspace
(`doi:10.5281/zenodo.24646113`, `gghv_full_s4_2026-11-06.lean`, 2026-11-29):

1. **Core variable-swap automorphism `φ₁(x, y) = (y, x)`** (`swapPoly`): involutive `K`-algebra
   automorphism of `K[x, y]` swapping `coeffXY` coordinates and negating `jacobianBracket`
   (`[φ₁(P), φ₁(Q)] = -φ₁([P, Q])`), preserving `IsPlanarKellerPair`.
2. **Core Laurent shear automorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})`** (`shearAut`): group of
   `K`-algebra automorphisms of `L^{(1)} = K[x^{±1}, y]` preserving `laurentBracket`
   (`[φ_{k,α}(P), φ_{k,α}(Q)] = φ_{k,α}([P, Q])`), preserving `(-1, k)`-homogeneous components,
   `vWeight (-1) k`, and `leadForm (-1) k`, and executing the Proposition 4.3 `φ₃ = shearAut 4 α`
   top-edge cut (`prop43_phi3_top_edge_cut`) converting `λ_P y^2 (x^4 y - α)^{14}` into
   `λ_P x^{48} y^{14} (x^4 y + α)^2` with nonzero corners at `(48, 14)` and `(56, 16)`.
3. **Unconditional Proposition 4.3 `esquina` endpoint & `k = 1` determination**
   (`prop43_laurent_face_endpoint_determination`): for every candidate `(a, b)` in
   `{(24, 7), (17, 5), (10, 3), (3, 1)}` and every `k ≥ 1` with
   `{en_{ρ,σ}(P₁), en_{ρ,σ}(Q₁)} = {(-k, 0), (k + 1, 1)}`, shared-direction orthogonality forces
   `k = 1`, `en(P₁) = (-1, 0)`, `en(Q₁) = (2, 1)`, `(ρ, σ) = (-2, 7)`, `v_{-2,7}(P₁) = 2`, and
   `v_{-2,7}(Q₁) = 3` (discharging `k ≠ 2` and all `k > 1` unconditionally).
4. **Core birational inversion-shear automorphism `Φ_c(x, y) = (x^{-1}, x^c y)`** (`invPowAut`):
   involutive `K`-algebra automorphism of `L^{(1)}` satisfying the exact polynomial-level Jacobian
   chain rule `[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} · Φ_c([P₁, Q₁])` (`laurentBracket_invPowAut`),
   mapping `[P₁, Q₁] = C κ` to `[Φ_4(P₁), Φ_4(Q₁)] = C (-κ) * X ^ 2` at `c = 4` and
   `[Φ_3(P₁), Φ_3(Q₁)] = C (-κ) * X` at `c = 3` (closing McCrary's open Laurent layer `R14`).
5. **Exact lattice-polygon equivalence & unconditional exclusion of pre-inversion and pre-`φ₃`
   Cases (a)/(b) Laurent Keller pairs** (`exists_preInversionAb_laurentKeller_iff_caseTwo`,
   `not_exists_preInversionAb_laurentKeller_pair`, `not_exists_preShearAb_laurentKeller_pair`,
   `preInversionC_laurentKeller_forcing`): exact equivalence across `Φ_4` between pre-inversion
   Laurent Keller pairs in `L^{(1)}` and the reduced polynomial normal forms in `K[x, y]`,
   yielding unconditional nonexistence of pre-inversion (and pre-`φ₃`) Cases (a)/(b) Laurent
   Keller pairs and forcing both the genuine negative-`x` Laurent pole `P₁.coeff (-1, 0) ≠ 0` and
   a nonzero `(-2, 7)`-weight-`(-1)` term `P₁.coeff (7k + 4, 2k + 1) ≠ 0` (`0 ≤ k ≤ 7`) in every
   pre-inversion Case (c) Laurent Keller pair.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

open scoped Classical
open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

/-! ### 1. Variable-Swap Automorphism `φ₁(x, y) = (y, x)` on `MvPolynomial (Fin 2) K` -/

section VariableSwap

variable {K : Type*} [CommRing K]

theorem swapPoly_monomXY (i j : ℕ) (r : K) :
    swapPoly (monomXY i j r) = monomXY j i r := by
  unfold swapPoly monomXY
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.monomial (xyExp i j) r) = _
  rw [MvPolynomial.rename_monomial, xyExp_swap_mapDomain]

theorem isPlanarKellerPair_swapPoly {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) :
    IsPlanarKellerPair (swapPoly P) (swapPoly Q) := by
  rcases h with ⟨κ, hκ⟩
  refine ⟨-κ, ?_⟩
  rw [jacobianBracket_swapPoly, hκ, swapPoly_C, Units.val_neg, map_neg]

end VariableSwap

/-! ### 2. Polynomial-Laurent Shear Automorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})` -/

section LaurentShear

variable {K : Type*} [Field K]

@[simp]
theorem shearAut_XInv (k : ℤ) (α : K) : shearAut k α XInv = XInv := by
  unfold XInv
  rw [shearAut_monom, pow_zero, mul_one]

theorem isWeightedHomog_shearAut (k d : ℤ) (α : K) {P : LaurentPolyY K}
    (hP : IsWeightedHomog (-1) k d P) :
    IsWeightedHomog (-1) k d (shearAut k α P) := by
  have he : homogPart (-1) k d (shearAut k α P) = shearAut k α P := by
    rw [homogPart_shearAut, homogPart_eq_self_of_isWeightedHomog hP]
  rw [← he]
  exact homogPart_isWeightedHomog (-1) k d (shearAut k α P)

theorem shearAut_four_x4y_sub_C (α : K) :
    shearAut 4 α (monom 4 1 1 - C α) = monom 4 1 1 := by
  rw [map_sub, shearAut_monom, shearAut_C, pow_one, mul_add]
  have hm1 : monom 4 0 (1 : K) * Y = monom 4 1 1 := by
    unfold Y; rw [monom_mul_monom]; simp
  have hm2 : monom 4 0 (1 : K) * monom (-4) 0 α = C α := by
    rw [monom_mul_monom, C_eq_monom]; norm_num
  rw [hm1, hm2, add_sub_cancel_right]

private theorem monom_four_one_pow (n : ℕ) :
    (monom 4 1 (1 : K)) ^ n = monom (4 * (n : ℤ)) n 1 := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_monom]; simp
  | succ n ih =>
    rw [pow_succ, ih, monom_mul_monom, mul_one]
    have hi : 4 * (n : ℤ) + 4 = 4 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hi]

/-- **Polynomial-Laurent GGHV Proposition 4.3 `φ₃ = shearAut 4 α` top-edge cut**:
for any `P₂ : LaurentPolyY K` of `(-1, 4)`-weight `8` whose top `(-1, 4)`-leading form is
`λ_P y^2 (x^4 y - α)^{14}` (`λ_P ≠ 0`, `α ≠ 0`), `P₁ := shearAut 4 α P₂` has:
- `vWeight (-1) 4 P₁ = 8`,
- `leadForm (-1) 4 P₁ = monom 56 16 λ_P + monom 52 15 (2 * λ_P * α) + monom 48 14 (λ_P * α ^ 2)`,
- nonzero corner coefficients `P₁.coeff (56, 16) = λ_P ≠ 0` and
  `P₁.coeff (48, 14) = λ_P * α ^ 2 ≠ 0` (with middle coefficient `P₁.coeff (52, 15) = 2 * λ_P * α`),
- and all `(-1, 4)`-weight-`8` support points of `P₁` restricted to `{(56, 16), (52, 15), (48, 14)}`
  (cutting away every top-face term of `y`-degree `< 14`). -/
theorem prop43_phi3_top_edge_cut {P₂ : LaurentPolyY K} {lamP α : K}
    (hlamP : lamP ≠ 0) (hα : α ≠ 0)
    (hvP₂ : vWeight (-1) 4 P₂ = 8)
    (hleadP₂ : leadForm (-1) 4 P₂ = C lamP * Y ^ 2 * (monom 4 1 1 - C α) ^ 14) :
    let P₁ := shearAut 4 α P₂
    vWeight (-1) 4 P₁ = 8 ∧
      leadForm (-1) 4 P₁ =
        monom 56 16 lamP + monom 52 15 (2 * lamP * α) + monom 48 14 (lamP * α ^ 2) ∧
      P₁.coeff (56, 16) = lamP ∧
      P₁.coeff (52, 15) = 2 * lamP * α ∧
      P₁.coeff (48, 14) = lamP * α ^ 2 ∧
      P₁.coeff (56, 16) ≠ 0 ∧
      P₁.coeff (48, 14) ≠ 0 ∧
      ∀ p ∈ P₁.coeff.support, weight (-1) 4 p = 8 →
        p = (56, 16) ∨ p = (52, 15) ∨ p = (48, 14) := by
  dsimp only
  have hv1 : vWeight (-1) 4 (shearAut 4 α P₂) = 8 := by
    rw [vWeight_shearAut, hvP₂]
  have hlead1 : leadForm (-1) 4 (shearAut 4 α P₂) =
      monom 56 16 lamP + monom 52 15 (2 * lamP * α) + monom 48 14 (lamP * α ^ 2) := by
    rw [leadForm_shearAut, hleadP₂, map_mul, map_mul, shearAut_C, map_pow, map_pow,
      shearAut_Y, shearAut_four_x4y_sub_C, monom_four_one_pow 14]
    have h56 : (4 : ℤ) * (14 : ℕ) = 56 := by norm_num
    rw [h56]
    have hexp : C lamP * (Y + monom (-4) 0 α) ^ 2 * monom 56 14 1 =
        (C lamP * (Y * (Y * monom 56 14 1))) +
        (C lamP * (monom (-4) 0 α * (Y * monom 56 14 1)) +
          C lamP * (Y * (monom (-4) 0 α * monom 56 14 1))) +
        C lamP * (monom (-4) 0 α * (monom (-4) 0 α * monom 56 14 1)) := by
      ring
    rw [hexp, C_eq_monom]
    unfold Y
    simp only [monom_mul_monom]
    norm_num
    have hmid : monom 52 15 (lamP * α) + monom 52 15 (lamP * α) =
        monom 52 15 (2 * lamP * α) := by
      rw [← monom_add]; congr 1; ring
    have hbot : monom 48 14 (lamP * (α * α)) = monom 48 14 (lamP * α ^ 2) := by
      congr 1; ring
    rw [hmid, hbot]
  have hcoeff_from_lead : ∀ (i : ℤ) (j : ℕ), weight (-1) 4 (i, j) = 8 →
      (shearAut 4 α P₂).coeff (i, j) = (leadForm (-1) 4 (shearAut 4 α P₂)).coeff (i, j) := by
    intro i j hw
    rw [coeff_leadForm, hv1]
    simp only [hw, ↓reduceIte]
  have hc56 : (shearAut 4 α P₂).coeff (56, 16) = lamP := by
    rw [hcoeff_from_lead 56 16 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  have hc52 : (shearAut 4 α P₂).coeff (52, 15) = 2 * lamP * α := by
    rw [hcoeff_from_lead 52 15 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  have hc48 : (shearAut 4 α P₂).coeff (48, 14) = lamP * α ^ 2 := by
    rw [hcoeff_from_lead 48 14 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  refine ⟨hv1, hlead1, hc56, hc52, hc48, hc56 ▸ hlamP, hc48 ▸ mul_ne_zero hlamP (pow_ne_zero 2 hα), ?_⟩
  intro p hp hwp
  have hpc : (leadForm (-1) 4 (shearAut 4 α P₂)).coeff p ≠ 0 := by
    rw [coeff_leadForm, hv1]
    simp only [hwp, ↓reduceIte]
    exact Finsupp.mem_support_iff.mp hp
  rw [hlead1, coeff_add, coeff_add, coeff_monom, coeff_monom, coeff_monom] at hpc
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3⟩
  have h1' : ((56 : ℤ), (16 : ℕ)) ≠ p := Ne.symm h1
  have h2' : ((52 : ℤ), (15 : ℕ)) ≠ p := Ne.symm h2
  have h3' : ((48 : ℤ), (14 : ℕ)) ≠ p := Ne.symm h3
  simp only [h1', h2', h3', ↓reduceIte, add_zero] at hpc
  exact hpc rfl

end LaurentShear

/-! ### 3. Unconditional Proposition 4.3 `esquina` Parallel-Edge & `k = 1` Determination -/

section Prop43EsquinaDetermination

/-- **Arithmetic kernel of GGHV Proposition 4.3 (`k = 1` & endpoint swap determination)**:
for any `(a, b) ∈ ℤ × ℤ` satisfying `2 * a = 7 * b - 1` and `1 ≤ b` (in particular, all four
Proposition 4.3 candidate corners `(24, 7), (17, 5), (10, 3), (3, 1)`), any integer `k ≥ 1`, and
any `{enP, enQ} = {(-k, 0), (k + 1, 1)}`, the edge vectors `(2a, 2b) - enP` and `(3a, 3b) - enQ`
are parallel (`CollinearOrigin`) **if and only if** `k = 1`, `enP = (-1, 0)`, and `enQ = (2, 1)` —
unconditionally excluding `k = 2` (and all `k > 1`) as well as the swapped assignment
`(enP, enQ) = ((k + 1, 1), (-k, 0))`. -/
theorem prop43_esquina_parallel_iff {a b k : ℤ} (hab : 2 * a = 7 * b - 1) (_hb : 1 ≤ b)
    (_hk : 1 ≤ k) {enP enQ : ℤ × ℤ}
    (hpair : (enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0))) :
    CollinearOrigin (2 * a - enP.1, 2 * b - enP.2) (3 * a - enQ.1, 3 * b - enQ.2) ↔
      k = 1 ∧ enP = (-1, 0) ∧ enQ = (2, 1) := by
  constructor
  · intro hcol
    unfold CollinearOrigin at hcol
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only at hcol
      have hfactor : (5 * b - 1) * (k - 1) = 0 := by
        have h2 : 2 * ((2 * a - -k) * (3 * b - 1) - (2 * b - 0) * (3 * a - (k + 1))) =
            2 * ((5 * b - 1) * (k - 1)) := by
          linear_combination -2 * hab
        have h0 : 2 * ((5 * b - 1) * (k - 1)) = 0 := by linarith
        omega
      have hb5 : 5 * b - 1 ≠ 0 := by omega
      have hk1 : k = 1 := by
        have := (mul_eq_zero.mp hfactor).resolve_left hb5
        omega
      subst hk1
      exact ⟨rfl, rfl, by norm_num⟩
    · exfalso
      dsimp only at hcol
      have hfactor : (5 * b - 1) * (3 - 2 * k) = 0 := by
        have h2 : 2 * ((2 * a - (k + 1)) * (3 * b - 0) - (2 * b - 1) * (3 * a - -k)) =
            (5 * b - 1) * (3 - 2 * k) := by
          linear_combination 3 * hab
        linarith
      have hb5 : 5 * b - 1 ≠ 0 := by omega
      have h2k : 3 - 2 * k = 0 := (mul_eq_zero.mp hfactor).resolve_left hb5
      omega
  · rintro ⟨rfl, rfl, rfl⟩
    unfold CollinearOrigin
    dsimp only
    linear_combination -hab

/-- **Unconditional GGHV Proposition 4.3 Laurent face-endpoint & direction determination**
(discharging McCrary's carried `Prop43Premises.k_ne2` directly on `LaurentPolyY K`):
for any nonzero `P₁, Q₁ ∈ L^{(1)}`, any primitive direction `(ρ, σ)` with `gcd(ρ, σ) = 1` and
`0 < ρ + σ`, any `(a, b) ∈ {(24, 7), (17, 5), (10, 3), (3, 1)}`, and any `k ≥ 1` with
`{enP, enQ} = {(-k, 0), (k + 1, 1)}`, if `IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP` and
`IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ`, then:
`k = 1`, `enP = (-1, 0)`, `enQ = (2, 1)`, `(ρ, σ) = (-2, 7)`, `vWeight (-2) 7 P₁ = 2`, and
`vWeight (-2) 7 Q₁ = 3`. -/
theorem prop43_laurent_face_endpoint_determination {K : Type*} [Field K]
    {P₁ Q₁ : LaurentPolyY K} {ρ σ a b k : ℤ}
    (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ)
    (hab_cand : (a, b) = (24, 7) ∨ (a, b) = (17, 5) ∨ (a, b) = (10, 3) ∨ (a, b) = (3, 1))
    (hk : 1 ≤ k) {enP enQ : ℤ × ℤ}
    (hpair : (enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0)))
    (hendP : IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP)
    (hendQ : IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ) :
    k = 1 ∧
      enP = (-1, 0) ∧
      enQ = (2, 1) ∧
      (ρ, σ) = (-2, 7) ∧
      vWeight (-2) 7 P₁ = 2 ∧
      vWeight (-2) 7 Q₁ = 3 := by
  have hab : 2 * a = 7 * b - 1 ∧ 1 ≤ b := by
    rcases hab_cand with h | h | h | h <;>
      { obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega }
  rcases hendP with ⟨pSt, hpSt, hpSt_eq, pEn, hpEn, hpEn_eq, -⟩
  rcases hendQ with ⟨qSt, hqSt, hqSt_eq, qEn, hqEn, hqEn_eq, -⟩
  have hwP_st := leadForm_isWeightedHomog ρ σ P₁ pSt hpSt
  have hwP_en := leadForm_isWeightedHomog ρ σ P₁ pEn hpEn
  have hwQ_st := leadForm_isWeightedHomog ρ σ Q₁ qSt hqSt
  have hwQ_en := leadForm_isWeightedHomog ρ σ Q₁ qEn hqEn
  unfold weight at hwP_st hwP_en hwQ_st hwQ_en
  have hp1 : pSt.1 = 2 * a := (Prod.mk.inj hpSt_eq).1
  have hp2 : (pSt.2 : ℤ) = 2 * b := (Prod.mk.inj hpSt_eq).2
  have hpe1 : pEn.1 = enP.1 := (Prod.mk.inj hpEn_eq).1
  have hpe2 : (pEn.2 : ℤ) = enP.2 := (Prod.mk.inj hpEn_eq).2
  have hq1 : qSt.1 = 3 * a := (Prod.mk.inj hqSt_eq).1
  have hq2 : (qSt.2 : ℤ) = 3 * b := (Prod.mk.inj hqSt_eq).2
  have hqe1 : qEn.1 = enQ.1 := (Prod.mk.inj hqEn_eq).1
  have hqe2 : (qEn.2 : ℤ) = enQ.2 := (Prod.mk.inj hqEn_eq).2
  rw [hp1, hp2] at hwP_st
  rw [hpe1, hpe2] at hwP_en
  rw [hq1, hq2] at hwQ_st
  rw [hqe1, hqe2] at hwQ_en
  have horthP : ρ * (2 * a - enP.1) + σ * (2 * b - enP.2) = 0 := by linarith
  have horthQ : ρ * (3 * a - enQ.1) + σ * (3 * b - enQ.2) = 0 := by linarith
  have hcol : CollinearOrigin (2 * a - enP.1, 2 * b - enP.2) (3 * a - enQ.1, 3 * b - enQ.2) := by
    unfold CollinearOrigin
    dsimp only
    by_cases hρ0 : ρ = 0
    · have hσ0 : σ ≠ 0 := by omega
      have hP2 : 2 * b - enP.2 = 0 :=
        (mul_eq_zero.mp (by rw [hρ0, zero_mul, zero_add] at horthP; exact horthP)).resolve_left hσ0
      have hQ2 : 3 * b - enQ.2 = 0 :=
        (mul_eq_zero.mp (by rw [hρ0, zero_mul, zero_add] at horthQ; exact horthQ)).resolve_left hσ0
      rw [hP2, hQ2, mul_zero, zero_mul]
    · apply mul_left_cancel₀ hρ0
      linear_combination (3 * b - enQ.2) * horthP - (2 * b - enP.2) * horthQ
  obtain ⟨hk1, henP_eq, henQ_eq⟩ :=
    (prop43_esquina_parallel_iff hab.1 hab.2 hk hpair).mp hcol
  rw [henP_eq] at horthP hpe1 hpe2
  rw [henQ_eq] at hqe1 hqe2
  dsimp only at horthP hpe1 hpe2 hqe1 hqe2
  have hrel_ρσ : 7 * ρ + 2 * σ = 0 := by
    have hb_mul : b * (7 * ρ + 2 * σ) = 0 := by
      linear_combination horthP - ρ * hab.1
    exact (mul_eq_zero.mp hb_mul).resolve_left (by omega)
  have hdvd2 : (2 : ℤ) ∣ ρ := by
    have h7 : (2 : ℤ) ∣ 7 * ρ := ⟨-σ, by linarith⟩
    have hcop : IsCoprime (2 : ℤ) 7 := ⟨-3, 1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h7
  rcases hdvd2 with ⟨t, rfl⟩
  have hσ_eq : σ = -7 * t := by omega
  subst hσ_eq
  have ht_neg : t < 0 := by omega
  have ht_abs : t.natAbs = 1 := by
    have h1 : Int.gcd (2 * t) (-7 * t) = Int.gcd 2 (-7) * t.natAbs := by
      rw [mul_comm 2 t, mul_comm (-7) t, Int.gcd_mul_left, mul_comm]
    have h27 : Int.gcd (2 : ℤ) (-7) = 1 := by decide
    rw [h1, h27, one_mul] at hgcd
    exact hgcd
  have ht_eq : t = -1 := by
    rcases Int.natAbs_eq_iff.mp ht_abs with rfl | rfl <;> omega
  subst ht_eq
  have hρ_val : (2 : ℤ) * -1 = -2 := by norm_num
  have hσ_val : (-7 : ℤ) * -1 = 7 := by norm_num
  refine ⟨hk1, henP_eq, henQ_eq, Prod.ext hρ_val hσ_val, ?_, ?_⟩
  · rw [hρ_val, hσ_val, henP_eq] at hwP_en
    dsimp only at hwP_en
    linarith
  · rw [hρ_val, hσ_val, henQ_eq] at hwQ_en
    dsimp only at hwQ_en
    linarith

end Prop43EsquinaDetermination

/-! ### 4. Birational Inversion-Shear `Φ_c(x, y) = (x^{-1}, x^c y)` & Polynomial-Level Chain Rule -/

section InversionShear

variable {K : Type*} [Field K]

@[simp]
theorem invPowAut_XInv (c : ℤ) : invPowAut c (XInv : LaurentPolyY K) = X := by
  unfold X XInv
  rw [invPowAut_monom]
  have h : c * ((0 : ℕ) : ℤ) - (-1) = 1 := by ring
  rw [h]

theorem invPowAut_bijective (c : ℤ) :
    Function.Bijective (invPowAut c : LaurentPolyY K → LaurentPolyY K) :=
  Function.Involutive.bijective (invPowAut_involutive c)

/-- At `c = 3` (`Φ_3(x, y) = (x^{-1}, x^3 y)`), `[P₁, Q₁] = C κ` transforms to
`[Φ_3(P₁), Φ_3(Q₁)] = C (-κ) * X` (`-κ x`), realizing GGHV §4's `[P, Q] = x` normal-form factor. -/
theorem laurentBracket_invPowAut_three_eq_X {P₁ Q₁ : LaurentPolyY K} {κ : K}
    (hPQ : laurentBracket P₁ Q₁ = C κ) :
    laurentBracket (invPowAut 3 P₁) (invPowAut 3 Q₁) = C (-κ) * X := by
  rw [laurentBracket_invPowAut, hPQ, invPowAut_C]
  have h1 : (3 : ℤ) - 2 = 1 := by norm_num
  rw [h1]
  change -X * C κ = C (-κ) * X
  apply ext_coeff; intro i j
  rw [C_eq_monom, C_eq_monom]
  unfold X
  rw [neg_mul, coeff_neg, monom_mul_monom, monom_mul_monom, coeff_monom, coeff_monom]
  have h10 : ((1 : ℤ) + 0, 0 + 0) = ((0 : ℤ) + 1, 0 + 0) := by norm_num
  rw [h10]
  split_ifs <;> ring

/-- At `c = 4` (`Φ_4(x, y) = (x^{-1}, x^4 y)`), `[P₁, Q₁] = C κ` transforms to
`[Φ_4(P₁), Φ_4(Q₁)] = C (-κ) * X ^ 2` (`-κ x^2`), realizing GGHV Proposition 4.3's `[P, Q] = x^2`
normal-form factor at the actual polynomial-Laurent level. -/
theorem laurentBracket_invPowAut_four_eq_X_sq {P₁ Q₁ : LaurentPolyY K} {κ : K}
    (hPQ : laurentBracket P₁ Q₁ = C κ) :
    laurentBracket (invPowAut 4 P₁) (invPowAut 4 Q₁) = C (-κ) * X ^ 2 := by
  rw [laurentBracket_invPowAut, hPQ, invPowAut_C]
  have h2 : (4 : ℤ) - 2 = 2 := by norm_num
  have hX2 : (X : LaurentPolyY K) ^ 2 = monom 2 0 1 := by
    simpa using X_pow_eq_monom (K := K) 2
  rw [h2, hX2]
  apply ext_coeff; intro i j
  rw [C_eq_monom, C_eq_monom, neg_mul, coeff_neg, monom_mul_monom, monom_mul_monom,
    coeff_monom, coeff_monom]
  have h20 : ((2 : ℤ) + 0, 0 + 0) = ((0 : ℤ) + 2, 0 + 0) := by norm_num
  rw [h20]
  split_ifs <;> ring

end InversionShear

/-! ### 5. Pre-Inversion Lattice Polygons in `L^{(1)}` & End-to-End Case (a)/(b) Laurent Exclusion -/

section PreInversionPolygonsAndExclusion

/-- Exact lattice convex hull `conv{(-1, 0), (0, 0), (32, 8), (56, 16), (48, 14)}` of `N(P₁)` in
`ℤ × ℕ` for GGHV Proposition 4.3 Case (c) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionCP (i : ℤ) (j : ℕ) : Prop :=
  0 ≤ 4 * (j : ℤ) - i ∧ 4 * (j : ℤ) - i ≤ 8 ∧ i - 3 * (j : ℤ) ≤ 8 ∧ 7 * (j : ℤ) - 2 * i ≤ 2

/-- Exact lattice convex hull `conv{(0, 0), (2, 1), (48, 12), (84, 24), (72, 21)}` of `N(Q₁)` in
`ℤ × ℕ` for GGHV Proposition 4.3 Case (c) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionCQ (i : ℤ) (j : ℕ) : Prop :=
  0 ≤ 4 * (j : ℤ) - i ∧ 4 * (j : ℤ) - i ≤ 12 ∧ i - 3 * (j : ℤ) ≤ 12 ∧
    7 * (j : ℤ) - 2 * i ≤ 3 ∧ 2 * (j : ℤ) ≤ i

theorem inPreInversionAbP_iff_caseTwo {i : ℤ} {j : ℕ} :
    inPreInversionAbP i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ inCaseTwoPolygonP (4 * (j : ℤ) - i).toNat j := by
  unfold inPreInversionAbP inCaseTwoPolygonP
  omega

theorem inPreInversionAbQ_iff_caseTwo {i : ℤ} {j : ℕ} :
    inPreInversionAbQ i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ inCaseTwoPolygonQ (4 * (j : ℤ) - i).toNat j := by
  unfold inPreInversionAbQ inCaseTwoPolygonQ
  omega

theorem inPreInversionCP_iff_caseOne {i : ℤ} {j : ℕ} :
    inPreInversionCP i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ inCaseOnePolygonP (4 * (j : ℤ) - i).toNat j := by
  unfold inPreInversionCP inCaseOnePolygonP
  omega

theorem inPreInversionCQ_iff_caseOne {i : ℤ} {j : ℕ} :
    inPreInversionCQ i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ inCaseOnePolygonQ (4 * (j : ℤ) - i).toNat j := by
  unfold inPreInversionCQ inCaseOnePolygonQ
  omega

section BridgeLemmas

variable {K : Type*} [Field K]

private theorem invPowAut_four_toPoly_bridge {S_L : ℤ → ℕ → Prop} {S_P : ℕ → ℕ → Prop}
    (hiff : ∀ (i : ℤ) (j : ℕ), S_L i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ S_P (4 * (j : ℤ) - i).toNat j)
    {P₁ : LaurentPolyY K} (hsupp : LaurentSupportedIn S_L P₁) :
    IsPolynomialSupport (invPowAut 4 P₁) ∧
      SupportedIn S_P (toPoly (invPowAut 4 P₁)) ∧
      ∀ a b : ℕ, coeffXY (toPoly (invPowAut 4 P₁)) a b = P₁.coeff (4 * (b : ℤ) - (a : ℤ), b) := by
  have hpoly : IsPolynomialSupport (invPowAut 4 P₁) := by
    intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_invPowAut] at hpc
    have hSL := hsupp (4 * (p.2 : ℤ) - p.1, p.2) (Finsupp.mem_support_iff.mpr hpc)
    have ⟨hnn, _⟩ := (hiff (4 * (p.2 : ℤ) - p.1) p.2).mp hSL
    omega
  have hSP : SupportedIn S_P (toPoly (invPowAut 4 P₁)) := by
    intro d hd
    have hcd : coeffXY (toPoly (invPowAut 4 P₁)) (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have hd_eq : xyExp (d 0) (d 1) = d := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [hd_eq]
      exact MvPolynomial.mem_support_iff.mp hd
    rw [coeffXY_toPoly, coeff_invPowAut] at hcd
    have hSL := hsupp (4 * (d 1 : ℤ) - (d 0 : ℤ), d 1) (Finsupp.mem_support_iff.mpr hcd)
    have ⟨_, hP_mem⟩ := (hiff (4 * (d 1 : ℤ) - (d 0 : ℤ)) (d 1)).mp hSL
    have htoNat : (4 * (d 1 : ℤ) - (4 * (d 1 : ℤ) - (d 0 : ℤ))).toNat = d 0 := by omega
    rwa [htoNat] at hP_mem
  refine ⟨hpoly, hSP, fun a b => ?_⟩
  rw [coeffXY_toPoly, coeff_invPowAut]

private theorem ofPoly_invPowAut_four_reverse {S_L : ℤ → ℕ → Prop} {S_P : ℕ → ℕ → Prop}
    (hiff : ∀ (i : ℤ) (j : ℕ), S_L i j ↔ 0 ≤ 4 * (j : ℤ) - i ∧ S_P (4 * (j : ℤ) - i).toNat j)
    {P : MvPolynomial (Fin 2) K} (hsupp : SupportedIn S_P P) :
    LaurentSupportedIn S_L (invPowAut 4 (ofPoly P)) ∧
      ∀ a b : ℕ, (invPowAut 4 (ofPoly P)).coeff (4 * (b : ℤ) - (a : ℤ), b) = coeffXY P a b := by
  refine ⟨?_, fun a b => ?_⟩
  · intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_invPowAut] at hpc
    by_cases hnn : 0 ≤ 4 * (p.2 : ℤ) - p.1
    · let a : ℕ := (4 * (p.2 : ℤ) - p.1).toNat
      have haZ : (a : ℤ) = 4 * (p.2 : ℤ) - p.1 := Int.toNat_of_nonneg hnn
      rw [← haZ, coeff_ofPoly_nat] at hpc
      have hm : xyExp a p.2 ∈ P.support := MvPolynomial.mem_support_iff.mpr hpc
      have hSP := hsupp _ hm
      simp only [xyExp_zero, xyExp_one] at hSP
      exact (hiff p.1 p.2).mpr ⟨hnn, hSP⟩
    · push Not at hnn
      exact absurd (coeff_ofPoly_neg P hnn p.2) hpc
  · rw [coeff_invPowAut]
    have hi : 4 * (b : ℤ) - (4 * (b : ℤ) - (a : ℤ)) = (a : ℤ) := by ring
    rw [hi, coeff_ofPoly_nat]

/-- **Exact equivalence across `Φ_4(x, y) = (x^{-1}, x^4 y)` for Cases (a)/(b)**:
existence of a Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) in `L^{(1)} = K[x^{±1}, y]`
supported in `inPreInversionAbP` and `inPreInversionAbQ` with `P₁.coeff (48, 14) ≠ 0` and
`P₁.coeff (56, 16) ≠ 0` is **logically equivalent** to existence of a polynomial pair
`P, Q ∈ K[x, y]` supported in `inCaseTwoPolygonP` and `inCaseTwoPolygonQ` with
`coeffXY P 8 14 ≠ 0`, `coeffXY P 8 16 ≠ 0`, and `jacobianBracket P Q = C c * X 0 ^ 2` (`c ≠ 0`). -/
theorem exists_preInversionAb_laurentKeller_iff_caseTwo :
    (∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversionAbP P₁ ∧
      LaurentSupportedIn inPreInversionAbQ Q₁ ∧
      P₁.coeff (48, 14) ≠ 0 ∧
      P₁.coeff (56, 16) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ↔
    (∃ (P Q : MvPolynomial (Fin 2) K) (c : K),
      c ≠ 0 ∧
      SupportedIn inCaseTwoPolygonP P ∧
      SupportedIn inCaseTwoPolygonQ Q ∧
      coeffXY P 8 14 ≠ 0 ∧
      coeffXY P 8 16 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 ^ 2) := by
  constructor
  · rintro ⟨P₁, Q₁, κ, hκ, hP₁, hQ₁, h48, h56, hBr₁⟩
    obtain ⟨hPpoly, hPsupp, hPcoeff⟩ :=
      invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionAbP_iff_caseTwo) hP₁
    obtain ⟨hQpoly, hQsupp, _⟩ :=
      invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionAbQ_iff_caseTwo) hQ₁
    let P := toPoly (invPowAut 4 P₁)
    let Q := toPoly (invPowAut 4 Q₁)
    refine ⟨P, Q, -κ, neg_ne_zero.mpr hκ, hPsupp, hQsupp, ?_, ?_, ?_⟩
    · dsimp [P]; rw [hPcoeff 8 14]; norm_num; exact h48
    · dsimp [P]; rw [hPcoeff 8 16]; norm_num; exact h56
    · apply ofPoly_injective
      rw [ofPoly_jacobianBracket, ofPoly_toPoly_of_isPolynomialSupport hPpoly,
        ofPoly_toPoly_of_isPolynomialSupport hQpoly, laurentBracket_invPowAut_four_eq_X_sq hBr₁,
        map_mul, map_pow, ofPoly_C, ofPoly_X_zero]
  · rintro ⟨P, Q, c, hc, hP, hQ, h814, h816, hBr⟩
    obtain ⟨hP₁supp, hP₁coeff⟩ :=
      ofPoly_invPowAut_four_reverse (fun _ _ => inPreInversionAbP_iff_caseTwo) hP
    obtain ⟨hQ₁supp, _⟩ :=
      ofPoly_invPowAut_four_reverse (fun _ _ => inPreInversionAbQ_iff_caseTwo) hQ
    let P₁ := invPowAut 4 (ofPoly P)
    let Q₁ := invPowAut 4 (ofPoly Q)
    refine ⟨P₁, Q₁, -c, neg_ne_zero.mpr hc, hP₁supp, hQ₁supp, ?_, ?_, ?_⟩
    · dsimp [P₁]
      have h := hP₁coeff 8 14
      norm_num at h
      rw [h]; exact h814
    · dsimp [P₁]
      have h := hP₁coeff 8 16
      norm_num at h
      rw [h]; exact h816
    · dsimp [P₁, Q₁]
      rw [laurentBracket_invPowAut, ← ofPoly_jacobianBracket, hBr, map_mul, map_pow,
        ofPoly_C, ofPoly_X_zero, map_mul, map_pow, invPowAut_C, invPowAut_X]
      have h2 : (4 : ℤ) - 2 = 2 := by norm_num
      have hXInv2 : (XInv : LaurentPolyY K) ^ 2 = monom (-2) 0 1 := by
        simpa using XInv_pow_eq_monom (K := K) 2
      rw [h2, hXInv2, C_eq_monom, C_eq_monom]
      have hunit : -monom 2 0 (1 : K) * (monom 0 0 c * monom (-2) 0 1) = monom 0 0 (-c) := by
        rw [neg_mul, monom_mul_monom, monom_mul_monom]
        norm_num
        apply ext_coeff; intro i j
        rw [coeff_neg, coeff_monom, coeff_monom]
        split_ifs <;> ring
      exact hunit

/-- **Exact equivalence across `Φ_4(x, y) = (x^{-1}, x^4 y)` for Case (c)** (`Case 1`):
existence of a Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) in `L^{(1)} = K[x^{±1}, y]`
supported in `inPreInversionCP` and `inPreInversionCQ` with `P₁.coeff (48, 14) ≠ 0` and
`P₁.coeff (56, 16) ≠ 0` is **logically equivalent** to existence of a polynomial pair
`P, Q ∈ K[x, y]` supported in `inCaseOnePolygonP` and `inCaseOnePolygonQ` with
`coeffXY P 8 14 ≠ 0`, `coeffXY P 8 16 ≠ 0`, and `jacobianBracket P Q = C c * X 0 ^ 2` (`c ≠ 0`). -/
theorem exists_preInversionC_laurentKeller_iff_caseOne :
    (∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversionCP P₁ ∧
      LaurentSupportedIn inPreInversionCQ Q₁ ∧
      P₁.coeff (48, 14) ≠ 0 ∧
      P₁.coeff (56, 16) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ↔
    (∃ (P Q : MvPolynomial (Fin 2) K) (c : K),
      c ≠ 0 ∧
      SupportedIn inCaseOnePolygonP P ∧
      SupportedIn inCaseOnePolygonQ Q ∧
      coeffXY P 8 14 ≠ 0 ∧
      coeffXY P 8 16 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 ^ 2) := by
  constructor
  · rintro ⟨P₁, Q₁, κ, hκ, hP₁, hQ₁, h48, h56, hBr₁⟩
    obtain ⟨hPpoly, hPsupp, hPcoeff⟩ :=
      invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionCP_iff_caseOne) hP₁
    obtain ⟨hQpoly, hQsupp, _⟩ :=
      invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionCQ_iff_caseOne) hQ₁
    let P := toPoly (invPowAut 4 P₁)
    let Q := toPoly (invPowAut 4 Q₁)
    refine ⟨P, Q, -κ, neg_ne_zero.mpr hκ, hPsupp, hQsupp, ?_, ?_, ?_⟩
    · dsimp [P]; rw [hPcoeff 8 14]; norm_num; exact h48
    · dsimp [P]; rw [hPcoeff 8 16]; norm_num; exact h56
    · apply ofPoly_injective
      rw [ofPoly_jacobianBracket, ofPoly_toPoly_of_isPolynomialSupport hPpoly,
        ofPoly_toPoly_of_isPolynomialSupport hQpoly, laurentBracket_invPowAut_four_eq_X_sq hBr₁,
        map_mul, map_pow, ofPoly_C, ofPoly_X_zero]
  · rintro ⟨P, Q, c, hc, hP, hQ, h814, h816, hBr⟩
    obtain ⟨hP₁supp, hP₁coeff⟩ :=
      ofPoly_invPowAut_four_reverse (fun _ _ => inPreInversionCP_iff_caseOne) hP
    obtain ⟨hQ₁supp, _⟩ :=
      ofPoly_invPowAut_four_reverse (fun _ _ => inPreInversionCQ_iff_caseOne) hQ
    let P₁ := invPowAut 4 (ofPoly P)
    let Q₁ := invPowAut 4 (ofPoly Q)
    refine ⟨P₁, Q₁, -c, neg_ne_zero.mpr hc, hP₁supp, hQ₁supp, ?_, ?_, ?_⟩
    · dsimp [P₁]
      have h := hP₁coeff 8 14
      norm_num at h
      rw [h]; exact h814
    · dsimp [P₁]
      have h := hP₁coeff 8 16
      norm_num at h
      rw [h]; exact h816
    · dsimp [P₁, Q₁]
      rw [laurentBracket_invPowAut, ← ofPoly_jacobianBracket, hBr, map_mul, map_pow,
        ofPoly_C, ofPoly_X_zero, map_mul, map_pow, invPowAut_C, invPowAut_X]
      have h2 : (4 : ℤ) - 2 = 2 := by norm_num
      have hXInv2 : (XInv : LaurentPolyY K) ^ 2 = monom (-2) 0 1 := by
        simpa using XInv_pow_eq_monom (K := K) 2
      rw [h2, hXInv2, C_eq_monom, C_eq_monom]
      have hunit : -monom 2 0 (1 : K) * (monom 0 0 c * monom (-2) 0 1) = monom 0 0 (-c) := by
        rw [neg_mul, monom_mul_monom, monom_mul_monom]
        norm_num
        apply ext_coeff; intro i j
        rw [coeff_neg, coeff_monom, coeff_monom]
        split_ifs <;> ring
      exact hunit

end BridgeLemmas

/-! ### Unconditional Exclusion of Pre-Inversion & Pre-`φ₃` Cases (a)/(b) Laurent Keller Pairs -/

/-- **Unconditional nonexistence of pre-inversion Cases (a)/(b) Laurent Keller pairs in
`L^{(1)} = K[x^{±1}, y]`**: over any field `K` of characteristic zero, there exist no Laurent
polynomials `P₁, Q₁ ∈ L^{(1)}` and nonzero scalar `κ ∈ K` supported in the GGHV Proposition 4.3
pre-inversion polygons `inPreInversionAbP` and `inPreInversionAbQ` with `P₁.coeff (48, 14) ≠ 0`,
`P₁.coeff (56, 16) ≠ 0`, and `[P₁, Q₁] = C κ`. -/
theorem not_exists_preInversionAb_laurentKeller_pair {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
        κ ≠ 0 ∧
        LaurentSupportedIn inPreInversionAbP P₁ ∧
        LaurentSupportedIn inPreInversionAbQ Q₁ ∧
        P₁.coeff (48, 14) ≠ 0 ∧
        P₁.coeff (56, 16) ≠ 0 ∧
        laurentBracket P₁ Q₁ = C κ := by
  intro hex
  exact not_exists_caseTwo_jacobian_counterexample
    (exists_preInversionAb_laurentKeller_iff_caseTwo.mp hex)

/-- **Unconditional nonexistence of pre-`φ₃` Cases (a)/(b) Laurent Keller pairs in
`L^{(1)} = K[x^{±1}, y]`**: over any field `K` of characteristic zero, there exists no Laurent
Keller pair `[P₂, Q₂] = C κ` (`κ ≠ 0`) with `vWeight (-1) 4 P₂ = 8` and Proposition 4.3 top
leading form `leadForm (-1) 4 P₂ = λ_P y^2 (x^4 y - α)^{14}` (`λ_P ≠ 0`, `α ≠ 0`) whose
`φ₃ = shearAut 4 α` image lands in the Cases (a)/(b) polygons `inPreInversionAbP` and
`inPreInversionAbQ`. -/
theorem not_exists_preShearAb_laurentKeller_pair {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
        κ ≠ 0 ∧
        lamP ≠ 0 ∧
        α ≠ 0 ∧
        laurentBracket P₂ Q₂ = C κ ∧
        vWeight (-1) 4 P₂ = 8 ∧
        leadForm (-1) 4 P₂ = C lamP * Y ^ 2 * (monom 4 1 1 - C α) ^ 14 ∧
        LaurentSupportedIn inPreInversionAbP (shearAut 4 α P₂) ∧
        LaurentSupportedIn inPreInversionAbQ (shearAut 4 α Q₂) := by
  rintro ⟨P₂, Q₂, κ, lamP, α, hκ, hlamP, hα, hBr₂, hvP₂, hleadP₂, hsuppP, hsuppQ⟩
  obtain ⟨_, _, _, _, _, h56, h48, _⟩ := prop43_phi3_top_edge_cut hlamP hα hvP₂ hleadP₂
  have hBr₁ : laurentBracket (shearAut 4 α P₂) (shearAut 4 α Q₂) = C κ :=
    laurentBracket_shearAut_eq_C 4 α κ hBr₂
  exact not_exists_preInversionAb_laurentKeller_pair
    ⟨shearAut 4 α P₂, shearAut 4 α Q₂, κ, hκ, hsuppP, hsuppQ, h48, h56, hBr₁⟩

/-- **Unconditional Laurent pole & negative-band escape forcing for pre-inversion Case (c)**:
over any field `K` of characteristic zero, every Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`)
supported in the GGHV Proposition 4.3 pre-inversion Case (c) polygons `inPreInversionCP` and
`inPreInversionCQ` with `P₁.coeff (48, 14) ≠ 0` and `P₁.coeff (56, 16) ≠ 0` satisfies:
1. `∃ k ∈ Finset.range 8, P₁.coeff (7 * (k : ℤ) + 4, 2 * k + 1) ≠ 0` (nonzero support on the
   `(-2, 7)`-weight-`(-1)` line `2i - 7j = 1`, strictly outside Cases (a)/(b)),
2. `P₁.coeff (52, 15) ≠ 0` and `(P₁.coeff (52, 15)) ^ 2 = 4 * P₁.coeff (56, 16) * P₁.coeff (48, 14)`,
3. `Q₁.coeff (72, 21) ≠ 0` and `Q₁.coeff (84, 24) ≠ 0`,
4. `P₁.coeff (-1, 0) ≠ 0` (hence `¬ IsPolynomialSupport P₁` — `P₁` MUST have a genuine `x^{-1}`
   Laurent term!) and `Q₁.coeff (2, 1) ≠ 0`. -/
theorem preInversionC_laurentKeller_forcing {K : Type*} [Field K] [CharZero K]
    {P₁ Q₁ : LaurentPolyY K} {κ : K} (hκ : κ ≠ 0)
    (hP₁ : LaurentSupportedIn inPreInversionCP P₁)
    (hQ₁ : LaurentSupportedIn inPreInversionCQ Q₁)
    (h48 : P₁.coeff (48, 14) ≠ 0)
    (h56 : P₁.coeff (56, 16) ≠ 0)
    (hBr₁ : laurentBracket P₁ Q₁ = C κ) :
    (∃ k ∈ Finset.range 8, P₁.coeff (7 * (k : ℤ) + 4, 2 * k + 1) ≠ 0) ∧
      P₁.coeff (52, 15) ≠ 0 ∧
      (P₁.coeff (52, 15)) ^ 2 = 4 * P₁.coeff (56, 16) * P₁.coeff (48, 14) ∧
      Q₁.coeff (72, 21) ≠ 0 ∧
      Q₁.coeff (84, 24) ≠ 0 ∧
      P₁.coeff (-1, 0) ≠ 0 ∧
      ¬ IsPolynomialSupport P₁ ∧
      Q₁.coeff (2, 1) ≠ 0 := by
  obtain ⟨hPpoly, hPsupp, hPcoeff⟩ :=
    invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionCP_iff_caseOne) hP₁
  obtain ⟨hQpoly, hQsupp, hQcoeff⟩ :=
    invPowAut_four_toPoly_bridge (fun _ _ => inPreInversionCQ_iff_caseOne) hQ₁
  obtain ⟨P, hP_def⟩ : ∃ P : MvPolynomial (Fin 2) K, P = toPoly (invPowAut 4 P₁) := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : MvPolynomial (Fin 2) K, Q = toPoly (invPowAut 4 Q₁) := ⟨_, rfl⟩
  have hPsupp' : SupportedIn inCaseOnePolygonP P := hP_def ▸ hPsupp
  have hQsupp' : SupportedIn inCaseOnePolygonQ Q := hQ_def ▸ hQsupp
  have h814 : coeffXY P 8 14 ≠ 0 := by
    rw [hP_def, hPcoeff 8 14]; norm_num; exact h48
  have h816 : coeffXY P 8 16 ≠ 0 := by
    rw [hP_def, hPcoeff 8 16]; norm_num; exact h56
  have hBr : jacobianBracket P Q = MvPolynomial.C (-κ) * MvPolynomial.X 0 ^ 2 := by
    apply ofPoly_injective
    rw [ofPoly_jacobianBracket, hP_def, hQ_def,
      ofPoly_toPoly_of_isPolynomialSupport hPpoly,
      ofPoly_toPoly_of_isPolynomialSupport hQpoly,
      laurentBracket_invPowAut_four_eq_X_sq hBr₁,
      map_mul, map_pow, ofPoly_C, ofPoly_X_zero]
  have hnegκ : -κ ≠ 0 := neg_ne_zero.mpr hκ
  obtain ⟨_, h815, hDisc, h12_21, h12_24, h10, h21⟩ :=
    caseOne_negativeBand_and_boundary_forcing hnegκ hPsupp' hQsupp' h814 h816 hBr
  obtain ⟨k, hk_mem, hk_ne⟩ :=
    caseOne_negativeBand_support_forcing hnegκ hPsupp' hQsupp' h814 h816 hBr
  have hk_P₁ : P₁.coeff (7 * (k : ℤ) + 4, 2 * k + 1) ≠ 0 := by
    rw [hP_def, hPcoeff k (2 * k + 1)] at hk_ne
    have hidx : 4 * ((2 * k + 1 : ℕ) : ℤ) - (k : ℤ) = 7 * (k : ℤ) + 4 := by
      push_cast; ring
    rwa [hidx] at hk_ne
  have hc52 : coeffXY P 8 15 = P₁.coeff (52, 15) := by
    rw [hP_def, hPcoeff 8 15]; norm_num
  have hc48 : coeffXY P 8 14 = P₁.coeff (48, 14) := by
    rw [hP_def, hPcoeff 8 14]; norm_num
  have hc56 : coeffXY P 8 16 = P₁.coeff (56, 16) := by
    rw [hP_def, hPcoeff 8 16]; norm_num
  have hqc72 : coeffXY Q 12 21 = Q₁.coeff (72, 21) := by
    rw [hQ_def, hQcoeff 12 21]; norm_num
  have hqc84 : coeffXY Q 12 24 = Q₁.coeff (84, 24) := by
    rw [hQ_def, hQcoeff 12 24]; norm_num
  have hc_m1 : coeffXY P 1 0 = P₁.coeff (-1, 0) := by
    rw [hP_def, hPcoeff 1 0]; norm_num
  have hqc21 : coeffXY Q 2 1 = Q₁.coeff (2, 1) := by
    rw [hQ_def, hQcoeff 2 1]; norm_num
  have hnot_poly : ¬ IsPolynomialSupport P₁ := by
    intro hpoly1
    have hge := hpoly1 (-1, 0) (Finsupp.mem_support_iff.mpr (hc_m1 ▸ h10))
    dsimp only at hge
    omega
  refine ⟨⟨k, hk_mem, hk_P₁⟩, hc52 ▸ h815, ?_, hqc72 ▸ h12_21, hqc84 ▸ h12_24,
    hc_m1 ▸ h10, hnot_poly, hqc21 ▸ h21⟩
  rwa [hc52, hc56, hc48] at hDisc

end PreInversionPolygonsAndExclusion

end TruthMines.JacobianConjecture
