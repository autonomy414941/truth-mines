import TruthMines.JacobianConjecture.Defs
import TruthMines.JacobianConjecture.SupportAndPuiseux
import TruthMines.JacobianConjecture.DarbouxBands
import TruthMines.JacobianConjecture.CaseTwoExclusion
import TruthMines.JacobianConjecture.LaurentWeightedAlgebra
import TruthMines.JacobianConjecture.JosephCentralTheorem

/-!
# Polynomial-Laurent GGHV Proposition 4.3 Reduction and Pre-Inversion Laurent Exclusion

Machine-checked Lean 4 formalization at the actual polynomial-Laurent level
`L^{(1)} = K[x^{±1}, y]` (`LaurentPolyY K`) and `K[x, y]` (`MvPolynomial (Fin 2) K`) of the
birational normal-form transformations and reduction steps of Guccione, Guccione, Horruitiner, and
Valqui (`arXiv:2204.14178`, Proposition 4.3, root-corner `(8, 28)` at degree pair `(72, 108)`),
closing the polynomial-Laurent layer (`R14`) and carried parallel-edge parameter hypothesis
(`k_ne2`) left unformalized in McCrary's dependency-closure workspace
(`doi:10.5281/zenodo.24646113`, `gghv_full_s4_2026-11-06.lean`, 2026-11-29):

1. **Variable-swap automorphism `φ₁(x, y) = (y, x)`** (`swapPoly`): involutive `K`-algebra
   automorphism of `K[x, y]` swapping `coeffXY` coordinates and negating `jacobianBracket`
   (`[φ₁(P), φ₁(Q)] = -φ₁([P, Q])`), preserving `IsPlanarKellerPair`.
2. **Laurent shear automorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})`** (`shearAut`): group of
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
4. **Birational inversion-shear automorphism `Φ_c(x, y) = (x^{-1}, x^c y)`** (`invPowAut`):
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

namespace TruthMines.JacobianConjecture

open scoped Classical
open LaurentPolyY

/-! ### 1. Variable-Swap Automorphism `φ₁(x, y) = (y, x)` on `MvPolynomial (Fin 2) K` -/

section VariableSwap

variable {K : Type*} [CommRing K]

/-- Coordinate-exchange `K`-algebra endomorphism `φ₁(x, y) = (y, x)` on `MvPolynomial (Fin 2) K`. -/
noncomputable def swapPoly : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom

@[simp]
theorem swapPoly_C (r : K) : swapPoly (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold swapPoly
  simp

@[simp]
theorem swapPoly_X_zero :
    swapPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = MvPolynomial.X 1 := by
  unfold swapPoly
  simp

@[simp]
theorem swapPoly_X_one :
    swapPoly (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = MvPolynomial.X 0 := by
  unfold swapPoly
  simp

theorem swapPoly_involutive (P : MvPolynomial (Fin 2) K) :
    swapPoly (swapPoly P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB => rw [map_add, map_add, ihA, ihB]
  | mul_X A i ihA =>
    rw [map_mul, map_mul, ihA]
    fin_cases i <;> simp

theorem swapPoly_monomXY (i j : ℕ) (r : K) :
    swapPoly (monomXY i j r) = monomXY j i r := by
  unfold swapPoly monomXY
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.monomial (xyExp i j) r) = _
  rw [MvPolynomial.rename_monomial]
  congr 2
  apply Finsupp.ext
  intro k
  fin_cases k
  · change (xyExp i j).mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = xyExp j i 0
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  · change (xyExp i j).mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = xyExp j i 1
    rw [Finsupp.mapDomain_equiv_apply]
    simp

theorem coeffXY_swapPoly (P : MvPolynomial (Fin 2) K) (i j : ℕ) :
    coeffXY (swapPoly P) i j = coeffXY P j i := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : MvPolynomial.monomial d r = monomXY (d 0) (d 1) r := by
      unfold monomXY
      congr 2
      apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [hd, swapPoly_monomXY]
    unfold coeffXY monomXY
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d 1 = i ∧ d 0 = j
    · have h1 : xyExp (d 1) (d 0) = xyExp i j := by rw [h.1, h.2]
      have h2 : xyExp (d 0) (d 1) = xyExp j i := by rw [h.2, h.1]
      simp only [h1, h2, ↓reduceIte]
    · have h1 : xyExp (d 1) (d 0) ≠ xyExp i j := fun heq =>
        h ⟨(xyExp_inj heq).1, (xyExp_inj heq).2⟩
      have h2 : xyExp (d 0) (d 1) ≠ xyExp j i := fun heq =>
        h ⟨(xyExp_inj heq).2, (xyExp_inj heq).1⟩
      simp only [h1, h2, ↓reduceIte]
  | add A B ihA ihB =>
    unfold coeffXY at *; simp [ihA, ihB]

theorem pderiv_zero_swapPoly (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (0 : Fin 2) (swapPoly P) =
      swapPoly (MvPolynomial.pderiv (1 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB => simp only [map_add, ihA, ihB]
  | mul_X A i ihA =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add]
    fin_cases i
    · dsimp
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [swapPoly_X_zero, h01, h10, mul_zero, zero_add, ihA, map_zero, map_mul]
    · dsimp
      simp only [swapPoly_X_one, MvPolynomial.pderiv_X_self, ihA, map_mul, map_one]

theorem pderiv_one_swapPoly (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (1 : Fin 2) (swapPoly P) =
      swapPoly (MvPolynomial.pderiv (0 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB => simp only [map_add, ihA, ihB]
  | mul_X A i ihA =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add]
    fin_cases i
    · dsimp
      simp only [swapPoly_X_zero, MvPolynomial.pderiv_X_self, ihA, map_mul, map_one]
    · dsimp
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [swapPoly_X_one, h01, h10, mul_zero, zero_add, ihA, map_zero, map_mul]

/-- `[φ₁(P), φ₁(Q)] = -φ₁([P, Q])` under `φ₁(x, y) = (y, x)`. -/
theorem jacobianBracket_swapPoly (P Q : MvPolynomial (Fin 2) K) :
    jacobianBracket (swapPoly P) (swapPoly Q) = -swapPoly (jacobianBracket P Q) := by
  unfold jacobianBracket
  rw [pderiv_zero_swapPoly, pderiv_one_swapPoly, pderiv_zero_swapPoly, pderiv_one_swapPoly,
    map_sub, map_mul, map_mul]
  ring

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

/-- Polynomial-Laurent `K`-algebra endomorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})` on
`LaurentPolyY K` (`L^{(1)} = K[x^{±1}, y]`), realizing the negative-`x` shears `φ₂` and `φ₃` of
GGHV Proposition 4.3 at the actual Laurent-polynomial level. -/
noncomputable def shearAut (k : ℤ) (α : K) : LaurentPolyY K →+* LaurentPolyY K :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap K (LaurentPolyY K))
    { toFun := fun m =>
        monom (Multiplicative.toAdd m).1 0 (1 : K) *
          (Y + monom (-k) 0 α) ^ (Multiplicative.toAdd m).2
      map_one' := by
        change monom 0 0 (1 : K) * (Y + monom (-k) 0 α) ^ 0 = 1
        rw [pow_zero, mul_one, ← one_eq_monom]
      map_mul' := fun a b => by
        let qa := Multiplicative.toAdd a
        let qb := Multiplicative.toAdd b
        change monom (qa.1 + qb.1) 0 (1 : K) * (Y + monom (-k) 0 α) ^ (qa.2 + qb.2) =
          (monom qa.1 0 (1 : K) * (Y + monom (-k) 0 α) ^ qa.2) *
            (monom qb.1 0 (1 : K) * (Y + monom (-k) 0 α) ^ qb.2)
        have hm : monom (qa.1 + qb.1) 0 (1 : K) =
            monom qa.1 0 (1 : K) * monom qb.1 0 (1 : K) := by
          rw [monom_mul_monom, zero_add, mul_one]
        rw [hm, pow_add]
        ring }
    (fun _ _ => Commute.all _ _)

@[simp]
theorem shearAut_monom (k : ℤ) (α : K) (i : ℤ) (j : ℕ) (r : K) :
    shearAut k α (monom i j r) = monom i 0 r * (Y + monom (-k) 0 α) ^ j := by
  unfold shearAut
  rw [show monom i j r = AddMonoidAlgebra.single (i, j) r from rfl,
    AddMonoidAlgebra.liftNCRingHom_single]
  change C r * (monom i 0 1 * (Y + monom (-k) 0 α) ^ j) =
    monom i 0 r * (Y + monom (-k) 0 α) ^ j
  rw [← mul_assoc, C_eq_monom, monom_mul_monom, zero_add, zero_add, mul_one]

@[simp]
theorem shearAut_C (k : ℤ) (α r : K) : shearAut k α (C r) = C r := by
  rw [C_eq_monom, shearAut_monom, pow_zero, mul_one]

@[simp]
theorem shearAut_X (k : ℤ) (α : K) : shearAut k α X = X := by
  unfold X
  rw [shearAut_monom, pow_zero, mul_one]

@[simp]
theorem shearAut_XInv (k : ℤ) (α : K) : shearAut k α XInv = XInv := by
  unfold XInv
  rw [shearAut_monom, pow_zero, mul_one]

@[simp]
theorem shearAut_Y (k : ℤ) (α : K) : shearAut k α Y = Y + monom (-k) 0 α := by
  conv_lhs => unfold Y
  rw [shearAut_monom, pow_one, ← one_eq_monom, one_mul]

/-- Group law `φ_{k, β} ∘ φ_{k, α} = φ_{k, α + β}` on `LaurentPolyY K`. -/
theorem shearAut_comp_apply (k : ℤ) (α β : K) (P : LaurentPolyY K) :
    shearAut k β (shearAut k α P) = shearAut k (α + β) P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [shearAut_monom, shearAut_monom, map_mul, map_pow, shearAut_monom, pow_zero, mul_one,
    map_add, shearAut_Y, shearAut_monom, pow_zero, mul_one]
  have hadd : Y + monom (-k) 0 β + monom (-k) 0 α = Y + monom (-k) 0 (α + β) := by
    rw [add_assoc, ← monom_add, add_comm β α]
  rw [hadd]

@[simp]
theorem shearAut_zero_apply (k : ℤ) (P : LaurentPolyY K) : shearAut k 0 P = P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [shearAut_monom, monom_zero, add_zero]
  have hYpow : (Y : LaurentPolyY K) ^ p.2 = monom 0 p.2 1 := Y_pow_eq_monom p.2
  rw [hYpow, monom_mul_monom, add_zero, zero_add, mul_one]

@[simp]
theorem shearAut_neg_cancel (k : ℤ) (α : K) (P : LaurentPolyY K) :
    shearAut k (-α) (shearAut k α P) = P := by
  rw [shearAut_comp_apply, add_neg_cancel, shearAut_zero_apply]

theorem shearAut_bijective (k : ℤ) (α : K) :
    Function.Bijective (shearAut k α : LaurentPolyY K → LaurentPolyY K) := by
  refine ⟨fun P Q h => ?_, fun P => ⟨shearAut k (-α) P, by rw [shearAut_comp_apply, neg_add_cancel, shearAut_zero_apply]⟩⟩
  have h1 := congrArg (shearAut k (-α)) h
  rwa [shearAut_neg_cancel, shearAut_neg_cancel] at h1

/-- **Exact Jacobian preservation under `shearAut`**:
`[φ_{k, α}(P), φ_{k, α}(Q)] = φ_{k, α}([P, Q])` in `LaurentPolyY K`. -/
theorem laurentBracket_shearAut (k : ℤ) (α : K) (P Q : LaurentPolyY K) :
    laurentBracket (shearAut k α P) (shearAut k α Q) = shearAut k α (laurentBracket P Q) := by
  rw [laurentBracket_comp_ringHom (shearAut k α) (shearAut_C k α) P Q]
  rw [shearAut_X, shearAut_Y, laurentBracket_add_right]
  have hXY : laurentBracket (X : LaurentPolyY K) Y = 1 := by
    unfold X Y
    rw [laurentBracket_monom]
    simp [← one_eq_monom]
  have hXmon : laurentBracket (X : LaurentPolyY K) (monom (-k) 0 α) = 0 := by
    unfold X
    rw [laurentBracket_monom]
    simp
  rw [hXY, hXmon, add_zero, mul_one]

theorem laurentBracket_shearAut_eq_C (k : ℤ) (α c : K) {P Q : LaurentPolyY K}
    (hPQ : laurentBracket P Q = C c) :
    laurentBracket (shearAut k α P) (shearAut k α Q) = C c := by
  rw [laurentBracket_shearAut, hPQ, shearAut_C]

/-! ### `(-1, k)`-Weight Preservation and the Proposition 4.3 `φ₃` Top-Edge Cut -/

private theorem isWeightedHomog_shearAut_monom (k : ℤ) (α : K) (i : ℤ) (j : ℕ) (r : K) :
    IsWeightedHomog (-1) k (weight (-1) k (i, j)) (shearAut k α (monom i j r)) := by
  rw [shearAut_monom]
  have hbase : IsWeightedHomog (-1) k (-i) (monom i 0 r) := by
    simpa [weight] using isWeightedHomog_monom (-1) k i 0 r
  have hstep : IsWeightedHomog (-1) k k (Y + monom (-k) 0 α) := by
    refine isWeightedHomog_add ?_ ?_
    · unfold Y
      simpa [weight] using isWeightedHomog_monom (K := K) (-1) k 0 1 1
    · simpa [weight] using isWeightedHomog_monom (-1) k (-k) 0 α
  have hpow : ∀ n : ℕ, IsWeightedHomog (-1) k (k * (n : ℤ)) ((Y + monom (-k) 0 α) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_eq_monom]
      simpa [weight] using isWeightedHomog_monom (K := K) (-1) k 0 0 1
    | succ n ih =>
      rw [pow_succ]
      have hm := isWeightedHomog_mul ih hstep
      have hw : k * (n : ℤ) + k = k * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hw] at hm
  have htot := isWeightedHomog_mul hbase (hpow j)
  have hw : -i + k * (j : ℤ) = weight (-1) k (i, j) := by unfold weight; ring
  rwa [hw] at htot

theorem isWeightedHomog_shearAut (k d : ℤ) (α : K) {P : LaurentPolyY K}
    (hP : IsWeightedHomog (-1) k d P) :
    IsWeightedHomog (-1) k d (shearAut k α P) := by
  rw [eq_sum_support P, map_sum]
  have hsum_hom : ∀ (s : Finset (ℤ × ℕ)),
      (∀ p ∈ s, weight (-1) k p = d) →
      IsWeightedHomog (-1) k d (∑ p ∈ s, shearAut k α (monom p.1 p.2 (P.coeff p))) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact isWeightedHomog_zero (-1) k d
    | cons p s _ ih =>
      rw [Finset.sum_cons]
      refine isWeightedHomog_add ?_ (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
      have hp := hs p (Finset.mem_cons_self p s)
      rw [← hp]
      exact isWeightedHomog_shearAut_monom k α p.1 p.2 (P.coeff p)
  exact hsum_hom P.coeff.support hP

theorem homogPart_shearAut (k d : ℤ) (α : K) (P : LaurentPolyY K) :
    homogPart (-1) k d (shearAut k α P) = shearAut k α (homogPart (-1) k d P) := by
  have homogPart_sum : ∀ (s : Finset (ℤ × ℕ)) (F : ℤ × ℕ → LaurentPolyY K),
      homogPart (-1) k d (∑ p ∈ s, F p) = ∑ p ∈ s, homogPart (-1) k d (F p) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      apply ext_coeff; intro i j; simp [coeff_homogPart]
    | cons p s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, homogPart_add, ih]
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, homogPart_sum]
  have hRHS_eq : homogPart (-1) k d P =
      ∑ p ∈ P.coeff.support,
        if weight (-1) k p = d then monom p.1 p.2 (P.coeff p) else 0 := by
    apply ext_coeff; intro i j
    rw [coeff_homogPart, coeff_sum]
    by_cases hmem : (i, j) ∈ P.coeff.support
    · rw [Finset.sum_eq_single (i, j)]
      · split_ifs <;> simp [coeff_monom]
      · intro p _ hne
        split_ifs
        · rw [coeff_monom]; simp only [hne, ↓reduceIte]
        · simp
      · intro hn; exact absurd hmem hn
    · rw [Finset.sum_eq_zero]
      · have hc0 : P.coeff (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [hc0]
      · intro p hp
        have hne : p ≠ (i, j) := fun heq => hmem (heq ▸ hp)
        split_ifs
        · rw [coeff_monom]; simp only [hne, ↓reduceIte]
        · simp
  rw [hRHS_eq, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hhom := isWeightedHomog_shearAut_monom k α p.1 p.2 (P.coeff p)
  by_cases hw : weight (-1) k p = d
  · simp only [hw, ↓reduceIte]
    rw [hw] at hhom
    exact homogPart_eq_self_of_isWeightedHomog hhom
  · simp only [hw, ↓reduceIte, map_zero]
    apply ext_coeff; intro i j
    rw [coeff_homogPart, coeff_zero]
    split_ifs with hwij
    · by_contra hne
      exact hw ((hhom (i, j) (Finsupp.mem_support_iff.mpr hne)).symm.trans hwij)
    · rfl

theorem vWeight_shearAut (k : ℤ) (α : K) (P : LaurentPolyY K) :
    vWeight (-1) k (shearAut k α P) = vWeight (-1) k P := by
  have hle : ∀ (β : K) (Q : LaurentPolyY K), Q ≠ 0 →
      vWeight (-1) k Q ≤ vWeight (-1) k (shearAut k β Q) := by
    intro β Q hQ
    have hL_ne : leadForm (-1) k Q ≠ 0 := leadForm_ne_zero (-1) k hQ
    have hshL_ne : shearAut k β (leadForm (-1) k Q) ≠ 0 := fun h0 =>
      hL_ne ((shearAut_bijective k β).1 (by rw [h0, map_zero]))
    have hpart_ne : homogPart (-1) k (vWeight (-1) k Q) (shearAut k β Q) ≠ 0 := by
      rw [homogPart_shearAut]; exact hshL_ne
    have hsupp_ne : (homogPart (-1) k (vWeight (-1) k Q) (shearAut k β Q)).coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hpart_ne (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
    obtain ⟨p, hp⟩ := hsupp_ne
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_homogPart] at hpc
    by_cases hw : weight (-1) k p = vWeight (-1) k Q
    · simp only [hw, ↓reduceIte] at hpc
      rw [← hw]
      exact weight_le_vWeight (Finsupp.mem_support_iff.mpr hpc)
    · simp only [hw, ↓reduceIte] at hpc
      exact absurd rfl hpc
  by_cases hP : P = 0
  · subst hP; rw [map_zero]
  · have hshP : shearAut k α P ≠ 0 := fun h0 =>
      hP ((shearAut_bijective k α).1 (by rw [h0, map_zero]))
    refine le_antisymm ?_ (hle α P hP)
    have hrev := hle (-α) (shearAut k α P) hshP
    rwa [shearAut_neg_cancel] at hrev

theorem leadForm_shearAut (k : ℤ) (α : K) (P : LaurentPolyY K) :
    leadForm (-1) k (shearAut k α P) = shearAut k α (leadForm (-1) k P) := by
  unfold leadForm
  rw [vWeight_shearAut, homogPart_shearAut]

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

/-- Birational inversion-shear `K`-algebra automorphism `Φ_c(x, y) = (x^{-1}, x^c y)` on
`LaurentPolyY K` (`L^{(1)} = K[x^{±1}, y]`), sending `x^i y^j ↦ x^{c j - i} y^j`.
At `c = 4`, `Φ_4(x, y) = (x^{-1}, x^4 y)` is the final Proposition 4.3 birational transformation
converting pre-inversion Laurent Keller pairs `[P₁, Q₁] = κ` into polynomial pairs `[P, Q] = -κ x^2`
(and at `c = 3`, `[Φ_3(P₁), Φ_3(Q₁)] = -κ x`), closing McCrary's open Laurent layer `R14`. -/
noncomputable def invPowAut (c : ℤ) : LaurentPolyY K →+* LaurentPolyY K :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap K (LaurentPolyY K))
    { toFun := fun m =>
        monom (c * ((Multiplicative.toAdd m).2 : ℤ) - (Multiplicative.toAdd m).1)
          (Multiplicative.toAdd m).2 (1 : K)
      map_one' := by
        change monom (c * (0 : ℤ) - 0) 0 (1 : K) = 1
        have h0 : c * (0 : ℤ) - 0 = 0 := by ring
        rw [h0, ← one_eq_monom]
      map_mul' := fun a b => by
        let qa := Multiplicative.toAdd a
        let qb := Multiplicative.toAdd b
        change monom (c * (((qa.2 + qb.2 : ℕ) : ℤ)) - (qa.1 + qb.1)) (qa.2 + qb.2) (1 : K) =
          monom (c * (qa.2 : ℤ) - qa.1) qa.2 (1 : K) *
            monom (c * (qb.2 : ℤ) - qb.1) qb.2 (1 : K)
        rw [monom_mul_monom, mul_one]
        have hi : c * (((qa.2 + qb.2 : ℕ) : ℤ)) - (qa.1 + qb.1) =
            (c * (qa.2 : ℤ) - qa.1) + (c * (qb.2 : ℤ) - qb.1) := by
          push_cast; ring
        rw [hi] }
    (fun _ _ => Commute.all _ _)

@[simp]
theorem invPowAut_monom (c : ℤ) (i : ℤ) (j : ℕ) (r : K) :
    invPowAut c (monom i j r) = monom (c * (j : ℤ) - i) j r := by
  unfold invPowAut
  rw [show monom i j r = AddMonoidAlgebra.single (i, j) r from rfl,
    AddMonoidAlgebra.liftNCRingHom_single]
  change C r * monom (c * (j : ℤ) - i) j 1 = monom (c * (j : ℤ) - i) j r
  rw [C_eq_monom, monom_mul_monom, zero_add, zero_add, mul_one]

@[simp]
theorem invPowAut_C (c : ℤ) (r : K) : invPowAut c (C r) = C r := by
  rw [C_eq_monom, invPowAut_monom]
  have h0 : c * ((0 : ℕ) : ℤ) - 0 = 0 := by ring
  rw [h0]

@[simp]
theorem invPowAut_X (c : ℤ) : invPowAut c (X : LaurentPolyY K) = XInv := by
  unfold X XInv
  rw [invPowAut_monom]
  have h : c * ((0 : ℕ) : ℤ) - 1 = -1 := by ring
  rw [h]

@[simp]
theorem invPowAut_XInv (c : ℤ) : invPowAut c (XInv : LaurentPolyY K) = X := by
  unfold X XInv
  rw [invPowAut_monom]
  have h : c * ((0 : ℕ) : ℤ) - (-1) = 1 := by ring
  rw [h]

@[simp]
theorem invPowAut_Y (c : ℤ) : invPowAut c (Y : LaurentPolyY K) = monom c 1 1 := by
  unfold Y
  rw [invPowAut_monom]
  have h : c * ((1 : ℕ) : ℤ) - 0 = c := by ring
  rw [h]

theorem coeff_invPowAut (c : ℤ) (P : LaurentPolyY K) (i : ℤ) (j : ℕ) :
    (invPowAut c P).coeff (i, j) = P.coeff (c * (j : ℤ) - i, j) := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, coeff_sum]
  by_cases hmem : (c * (j : ℤ) - i, j) ∈ P.coeff.support
  · rw [Finset.sum_eq_single (c * (j : ℤ) - i, j)]
    · rw [invPowAut_monom]
      have hi : c * (j : ℤ) - (c * (j : ℤ) - i) = i := by ring
      rw [hi, coeff_monom_same]
    · intro p _ hne
      rw [invPowAut_monom, coeff_monom]
      have hne' : (c * (p.2 : ℤ) - p.1, p.2) ≠ (i, j) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        apply hne
        ext
        · dsimp; subst h2; linarith
        · exact h2
      simp only [hne', ↓reduceIte]
    · intro hn; exact absurd hmem hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro p hp
      rw [invPowAut_monom, coeff_monom]
      have hne' : (c * (p.2 : ℤ) - p.1, p.2) ≠ (i, j) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hpeq : p = (c * (j : ℤ) - i, j) :=
          Prod.ext (by subst h2; linarith) h2
        exact hmem (hpeq ▸ hp)
      simp only [hne', ↓reduceIte]

@[simp]
theorem invPowAut_involutive (c : ℤ) (P : LaurentPolyY K) :
    invPowAut c (invPowAut c P) = P := by
  apply ext_coeff; intro i j
  rw [coeff_invPowAut, coeff_invPowAut]
  have hi : c * (j : ℤ) - (c * (j : ℤ) - i) = i := by ring
  rw [hi]

theorem invPowAut_bijective (c : ℤ) :
    Function.Bijective (invPowAut c : LaurentPolyY K → LaurentPolyY K) :=
  Function.Involutive.bijective (invPowAut_involutive c)

/-- **Exact polynomial-level Jacobian chain rule for `Φ_c(x, y) = (x^{-1}, x^c y)`**
(closing McCrary's open Laurent layer `R14` in `L^{(1)} = K[x^{±1}, y]`):
`[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} · Φ_c([P₁, Q₁])`. -/
theorem laurentBracket_invPowAut (c : ℤ) (P₁ Q₁ : LaurentPolyY K) :
    laurentBracket (invPowAut c P₁) (invPowAut c Q₁) =
      -monom (c - 2) 0 1 * invPowAut c (laurentBracket P₁ Q₁) := by
  rw [laurentBracket_comp_ringHom (invPowAut c) (invPowAut_C c) P₁ Q₁]
  rw [invPowAut_X, invPowAut_Y]
  have hbr_coords : laurentBracket (XInv : LaurentPolyY K) (monom c 1 1) = -monom (c - 2) 0 1 := by
    unfold XInv
    rw [laurentBracket_monom]
    simp only [Nat.one_ne_zero, and_false, ↓reduceIte]
    have hi : (-1 : ℤ) + c - 1 = c - 2 := by ring
    rw [hi]
    apply ext_coeff; intro i j
    rw [coeff_neg, coeff_monom, coeff_monom]
    split_ifs <;> norm_num
  rw [hbr_coords]
  ring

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

/-- Support containment of a Laurent polynomial `P : LaurentPolyY K` in `S : ℤ → ℕ → Prop`. -/
def LaurentSupportedIn {K : Type*} [Field K] (S : ℤ → ℕ → Prop) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, S p.1 p.2

/-- Exact lattice convex hull `conv{(-1, 0), (0, 0), (48, 14), (56, 16)}` of `N(P₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbP (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 8 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 2

/-- Exact lattice convex hull `conv{(0, 0), (2, 1), (72, 21), (84, 24)}` of `N(Q₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbQ (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 12 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 3 ∧ 2 * (j : ℤ) ≤ i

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
