import TruthMines.Pi3CongruentSelmerAsymptotics.LocalKummerPlaces
import TruthMines.Pi3CongruentSelmerAsymptotics.LaplacianParity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log

/-!
# Adelic `2`-Selmer Groups, Exact Rank-Shift Identity, Parity, and `16`-Partition Character Sums

For `n ∈ S(∞, h)` (`h ∈ {5, 13}`, i.e. squarefree `n ≡ h (mod 24)` whose prime factors satisfy
`p ≡ 1 (mod 4)`), this module:
1. Defines the genuine adelic `2`-Selmer group `Selmer2 hm` of `pi3CongruentCurve ℚ m` cut out
   inside `H¹(ℚ, E[2]) ≅ (ℚˣ / (ℚˣ)²)²` by the local Kummer images over `ℝ` and `ℚ_[ℓ]` for
   **every** prime `ℓ`, and proves `(pi3KummerHom _).range ≤ Selmer2 hm`.
2. Parametrizes all rational square classes unramified outside `{3} ∪ n.primeFactors` via
   `pi3CandidateHom n`, translates every local place condition (`ℝ`, `ℚ_[2]`, `ℚ_[3]`,
   ramified `ℚ_[p]`, unramified `ℚ_[ℓ]`), and establishes canonical group equivalences
   `Selmer2 (+n) ≃+ ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)` and
   `Selmer2 (-n) ≃+ ZMod 2 × ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)`.
3. Deduces the exact `2`-Selmer rank-shift identity
   `selmerCardTwoPi3 n = 2 * selmerCardPi3 n` (`selmerRankTwoPi3 n = selmerRankPi3 n + 1`)
   between Bhowmick's `(2π/3)`-congruent curve `E_{n, 2π/3} = E_{-n, π/3}` and Bhowmick–Pal's
   `(π/3)`-congruent curve `E_{n, π/3}`, together with a pure-Lean re-proof of Wei–Guo's
   `2`-Selmer parity theorem (`arXiv:2210.01678`, Theorem 1.3; Bhowmick–Pal Theorem 6.1):
   `Even (selmerRankPi3 n)` for `n ∈ S(∞, 5)` and `Odd (selmerRankPi3 n)` (`selmerRankPi3 n ≥ 1`,
   `selmerCardPi3 n ≥ 8`) for `n ∈ S(∞, 13)`.
4. Expands `Nat.card (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))` via `𝔽₂`-character
   orthogonality into the `16`-variable Heath-Brown Jacobi character sum over ordered factorizations
   `n = ∏_{u : Fin 16} D_u` and classifies all unlinked subsets of `Fin 16`.
-/

set_option autoImplicit false

namespace TruthMines.Pi3CongruentSelmerAsymptotics

/-! ### Finite Decidable Helpers (Outside `Classical`) -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private theorem ramified_linear_equiv_zmod2
    (xi yi Lii Sx Sy ti : ZMod 2) :
    ((xi = 0 ∧ Sx = 0 ∧ yi = 0 ∧ Sy = 0) ∨
     (xi = 1 ∧ Sx = ti + Lii ∧ yi = 1 ∧ Sy = Lii) ∨
     (xi = 0 ∧ Sx = ti ∧ yi = 1 ∧ Sy = Lii) ∨
     (xi = 1 ∧ Sx = Lii ∧ yi = 0 ∧ Sy = 0)) ↔
    ((Lii * xi + Sx) + ti * yi = 0 ∧ Lii * yi + Sy = 0) := by
  rcases zmod2_cases xi with rfl | rfl <;>
    rcases zmod2_cases yi with rfl | rfl <;>
    rcases zmod2_cases Lii with rfl | rfl <;>
    rcases zmod2_cases Sx with rfl | rfl <;>
    rcases zmod2_cases Sy with rfl | rfl <;>
    rcases zmod2_cases ti with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

private theorem jacobi_two_three : jacobiSym 2 3 = -1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_two (by decide)]
  rfl

private theorem jacobi_one_three : jacobiSym 1 3 = 1 :=
  jacobiSym.one_left 3

open WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Classical

/-! ## Section 1: Admissible Sample `S(X, h)` and Genuine Adelic `2`-Selmer Group -/

/-- Bhowmick–Pal (`arXiv:2602.08912v2`, Definition 1.1) and Bhowmick (`Proc. Math. Sci.` 136:61,
Section 1) admissibility predicate: `n` is squarefree, `n ≡ h (mod 24)`, and every prime factor
`p ∣ n` satisfies `p ≡ 1 (mod 4)`. -/
def AdmissiblePi3 (h n : ℕ) : Prop :=
  Squarefree n ∧ n % 24 = h ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1

/-- Finite sample `S(X, h) = {1 ≤ n ≤ X : AdmissiblePi3 h n}` (`h ∈ {5, 13}`). -/
noncomputable def pi3SampleFinset (h X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (AdmissiblePi3 h)

theorem mem_pi3SampleFinset_iff {h X n : ℕ} :
    n ∈ pi3SampleFinset h X ↔ 1 ≤ n ∧ n ≤ X ∧ AdmissiblePi3 h n := by
  simp [pi3SampleFinset, Finset.mem_Icc, and_assoc]

theorem AdmissiblePi3.five_le {h n : ℕ} (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    5 ≤ n := by
  have hmod := hn.2.1
  rcases hh with rfl | rfl <;> omega

theorem AdmissiblePi3.ne_zero {h n : ℕ} (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    n ≠ 0 := by
  have := hn.five_le hh; omega

theorem AdmissiblePi3.pos {h n : ℕ} (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    0 < n := by
  have := hn.five_le hh; omega

theorem AdmissiblePi3.primeFactors_card_pos {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    1 ≤ n.primeFactors.card := by
  have h5 := hn.five_le hh
  have hne1 : n ≠ 1 := by omega
  have hne0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
  exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne0⟩⟩

theorem AdmissiblePi3.not_dvd_three {h n : ℕ} (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    ¬(3 ∣ n) := by
  have hmod := hn.2.1
  rcases hh with rfl | rfl <;> omega

theorem AdmissiblePi3.intCast_zmod8_pos {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    ((n : ℤ) : ZMod 8) = 5 := by
  have hmod8 : n % 8 = 5 := by
    have hmod := hn.2.1
    rcases hh with rfl | rfl <;> omega
  have h1 : ((n : ℤ) : ZMod 8) = (n : ZMod 8) := Int.cast_natCast n
  rw [h1]
  have h2 : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  conv_lhs => rw [h2, hmod8]
  push_cast
  have h80 : (8 : ZMod 8) = 0 := rfl
  rw [h80, zero_mul, zero_add]

theorem AdmissiblePi3.intCast_zmod8_neg {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    (Int.cast (-(n : ℤ)) : ZMod 8) = 3 := by
  rw [Int.cast_neg, hn.intCast_zmod8_pos hh]
  rfl

theorem AdmissiblePi3.prime_mod_four {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : p % 4 = 1 :=
  hn.2.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem AdmissiblePi3.prime_ne_two {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  have h4 := hn.prime_mod_four hp; omega

theorem AdmissiblePi3.prime_ne_three {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : p ≠ 3 := by
  have h4 := hn.prime_mod_four hp; omega

theorem AdmissiblePi3.padicValNat_eq_one {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : padicValNat p n = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne0 := (Nat.mem_primeFactors.mp hp).2.2
  let _ : Fact p.Prime := ⟨hprime⟩
  have hne : padicValNat p n ≠ 0 := by
    rwa [← dvd_iff_padicValNat_ne_zero hne0]
  by_contra hne1
  have hge2 : 2 ≤ padicValNat p n := by omega
  have hdvd_sq : p ^ 2 ∣ n :=
    dvd_trans (pow_dvd_pow p hge2) pow_padicValNat_dvd
  rw [sq] at hdvd_sq
  exact hprime.not_isUnit (hn.1 p hdvd_sq)

theorem AdmissiblePi3.padicValInt_pos_eq_one {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : padicValInt p (n : ℤ) = 1 := by
  rw [padicValInt.of_nat, hn.padicValNat_eq_one hp]

theorem AdmissiblePi3.padicValInt_neg_eq_one {h n p : ℕ} (hn : AdmissiblePi3 h n)
    (hp : p ∈ n.primeFactors) : padicValInt p (-(n : ℤ)) = 1 := by
  change padicValNat p (-(n : ℤ)).natAbs = 1
  rw [Int.natAbs_neg]
  exact hn.padicValInt_pos_eq_one hp

/-- Genuine adelic `2`-Selmer subgroup `Sel^{(2)}(E_{m, π/3} / ℚ)` inside
`H¹(ℚ, E[2]) ≅ Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)`, defined by intersecting the
pullbacks of the local Kummer images over `ℝ` and over `ℚ_[ℓ]` for **every** prime `ℓ`. -/
def Selmer2 {m : ℤ} (hm : m ≠ 0) :
    AddSubgroup (Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) where
  carrier c :=
    pi3LocalMap (Rat.castHom ℝ) c ∈
      (pi3KummerHom (six_mul_cast_ne_zero (K := ℝ) hm)).range ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      pi3LocalMap (Rat.castHom ℚ_[ℓ]) c ∈
        (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[ℓ]) hm)).range
  zero_mem' := by
    refine ⟨?_, fun ℓ _ ↦ ?_⟩
    · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  add_mem' {a b} ha hb := by
    refine ⟨?_, fun ℓ _ ↦ ?_⟩
    · rw [map_add]; exact add_mem ha.1 hb.1
    · rw [map_add]; exact add_mem (ha.2 ℓ) (hb.2 ℓ)
  neg_mem' {a} ha := by
    refine ⟨?_, fun ℓ _ ↦ ?_⟩
    · rw [map_neg]; exact neg_mem ha.1
    · rw [map_neg]; exact neg_mem (ha.2 ℓ)

theorem mem_selmer2_iff {m : ℤ} (hm : m ≠ 0)
    (c : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) :
    c ∈ Selmer2 hm ↔
      pi3LocalMap (Rat.castHom ℝ) c ∈
        (pi3KummerHom (six_mul_cast_ne_zero (K := ℝ) hm)).range ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        pi3LocalMap (Rat.castHom ℚ_[ℓ]) c ∈
          (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[ℓ]) hm)).range :=
  Iff.rfl

/-- Every global rational point on `E_{m, π/3}(ℚ)` maps via `pi3KummerHom` into `Selmer2 hm`
(so `E_{m, π/3}(ℚ) / 2 E_{m, π/3}(ℚ) ↪ Selmer2 hm`). -/
theorem pi3KummerHom_mem_selmer2 {m : ℤ} (hm : m ≠ 0)
    (P : (pi3CongruentCurve ℚ m).toAffine.Point) :
    pi3KummerHom (six_mul_cast_ne_zero (K := ℚ) hm) P ∈ Selmer2 hm := by
  rw [mem_selmer2_iff]
  refine ⟨?_, fun ℓ _ ↦ ?_⟩
  · rw [pi3LocalMap_pi3KummerHom (Rat.castHom ℝ)
      (six_mul_cast_ne_zero (K := ℚ) hm) (six_mul_cast_ne_zero (K := ℝ) hm) P]
    exact ⟨_, rfl⟩
  · rw [pi3LocalMap_pi3KummerHom (Rat.castHom ℚ_[ℓ])
      (six_mul_cast_ne_zero (K := ℚ) hm) (six_mul_cast_ne_zero (K := ℚ_[ℓ]) hm) P]
    exact ⟨_, rfl⟩

/-- Size `# Sel^{(2)}(E_{n, π/3} / ℚ)` of the `2`-Selmer group of `E_{n, π/3}`. -/
noncomputable def selmerCardPi3 (n : ℕ) : ℕ :=
  if hn : n = 0 then 0 else Nat.card (Selmer2 (m := (n : ℤ)) (Int.natCast_ne_zero.mpr hn))

/-- Size `# Sel^{(2)}(E_{n, 2π/3} / ℚ)` of the `2`-Selmer group of
`E_{n, 2π/3} = twoPi3CongruentCurve ℚ n = pi3CongruentCurve ℚ (-n)`. -/
noncomputable def selmerCardTwoPi3 (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else Nat.card (Selmer2 (m := -(n : ℤ)) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)))

/-- `2`-torsion-quotiented `2`-Selmer rank `s(E_{n, π/3}) := dim_{𝔽₂} Sel^{(2)}(E_{n, π/3}/ℚ) - 2`
(Bhowmick–Pal `arXiv:2602.08912v2`, Section 1), characterized by `# Sel^{(2)} = 4 · 2^s`. -/
noncomputable def selmerRankPi3 (n : ℕ) : ℕ :=
  Nat.log 2 (selmerCardPi3 n) - 2

/-- `2`-torsion-quotiented `2`-Selmer rank `s(E_{n, 2π/3}) := dim_{𝔽₂} Sel^{(2)}(E_{n, 2π/3}/ℚ) - 2`
(Bhowmick, `Proc. Math. Sci.` 136:61, Section 1). -/
noncomputable def selmerRankTwoPi3 (n : ℕ) : ℕ :=
  Nat.log 2 (selmerCardTwoPi3 n) - 2

/-! ## Section 2: Canonical Signed-Prime-Subset Parametrization of Unramified Square Classes -/

private theorem fieldSquareClassMap_of_eq {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {a : K} {b : L} (ha : a ≠ 0) (hb : b ≠ 0) (h : f a = b) :
    fieldSquareClassMap f (fieldSquareClassOf a ha) = fieldSquareClassOf b hb := by
  rw [fieldSquareClassMap_of]
  unfold fieldSquareClassOf; congr 1; apply Units.ext; exact h

/-- Canonical enumeration `Fin n.primeFactors.card ≃ n.primeFactors` of the distinct prime factors
of `n`. -/
noncomputable def pi3IdxEquiv (n : ℕ) : Fin n.primeFactors.card ≃ n.primeFactors :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe n.primeFactors)).symm

/-- The `i`-th distinct prime factor of `n`. -/
noncomputable def pi3Prime (n : ℕ) (i : Fin n.primeFactors.card) : ℕ :=
  (pi3IdxEquiv n i).1

theorem pi3Prime_mem (n : ℕ) (i : Fin n.primeFactors.card) :
    pi3Prime n i ∈ n.primeFactors :=
  (pi3IdxEquiv n i).2

theorem pi3Prime_prime (n : ℕ) (i : Fin n.primeFactors.card) :
    (pi3Prime n i).Prime :=
  Nat.prime_of_mem_primeFactors (pi3Prime_mem n i)

theorem pi3Prime_ne_zero (n : ℕ) (i : Fin n.primeFactors.card) :
    pi3Prime n i ≠ 0 :=
  (pi3Prime_prime n i).ne_zero

theorem pi3Prime_pos (n : ℕ) (i : Fin n.primeFactors.card) :
    0 < pi3Prime n i :=
  (pi3Prime_prime n i).pos

theorem pi3Prime_injective (n : ℕ) : Function.Injective (pi3Prime n) :=
  fun _ _ h ↦ (pi3IdxEquiv n).injective (Subtype.ext h)

theorem prod_pi3Prime_eq {n : ℕ} (hsq : Squarefree n) :
    ∏ i : Fin n.primeFactors.card, pi3Prime n i = n := by
  have h1 : (∏ i : Fin n.primeFactors.card, pi3Prime n i) =
      ∏ p : n.primeFactors, (p : ℕ) :=
    Fintype.prod_equiv (pi3IdxEquiv n) _ _ (fun _ ↦ rfl)
  rw [h1, Finset.prod_coe_sort n.primeFactors (fun p ↦ p)]
  exact Nat.prod_primeFactors_of_squarefree hsq

private theorem fieldSquareClass_pow_zmod2_add {K : Type*} [Field K]
    (c : FieldSquareClass K) (a b : ZMod 2) :
    c ^ (a + b).val = c ^ a.val * c ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · change c ^ 0 = c ^ 0 * c ^ 0; simp
  · change c ^ 1 = c ^ 0 * c ^ 1; simp
  · change c ^ 1 = c ^ 1 * c ^ 0; simp
  · change c ^ 0 = c ^ 1 * c ^ 1
    rw [pow_zero, pow_one, fieldSquareClass_mul_self]

/-- Multiplicative square class in `FieldSquareClass ℚ` represented by
`(-1)^ε · 3^α · ∏_i p_i^{x_i}`. -/
noncomputable def pi3CandidateMul (n : ℕ) (ε α : ZMod 2)
    (x : Fin n.primeFactors.card → ZMod 2) : FieldSquareClass ℚ :=
  (fieldSquareClassOf (-1 : ℚ) (by norm_num)) ^ ε.val *
    (fieldSquareClassOf ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))) ^ α.val *
    ∏ i : Fin n.primeFactors.card,
      (fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
        (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (x i).val

/-- Group homomorphism `(ZMod 2 × ZMod 2 × (Fin k → ZMod 2)) →+ Additive (FieldSquareClass ℚ)`
parametrizing rational square classes supported on `{-1, 3} ∪ n.primeFactors`. -/
noncomputable def pi3CandidateHom (n : ℕ) :
    (ZMod 2 × ZMod 2 × (Fin n.primeFactors.card → ZMod 2)) →+
      Additive (FieldSquareClass ℚ) where
  toFun v := Additive.ofMul (pi3CandidateMul n v.1 v.2.1 v.2.2)
  map_zero' := by
    change Additive.ofMul (pi3CandidateMul n 0 0 0) = 0
    unfold pi3CandidateMul
    have h0 : (0 : ZMod 2).val = 0 := rfl
    simp [h0]
  map_add' u v := by
    change Additive.ofMul (pi3CandidateMul n (u.1 + v.1) (u.2.1 + v.2.1) (u.2.2 + v.2.2)) =
      Additive.ofMul (pi3CandidateMul n u.1 u.2.1 u.2.2 * pi3CandidateMul n v.1 v.2.1 v.2.2)
    congr 1
    unfold pi3CandidateMul
    rw [fieldSquareClass_pow_zmod2_add, fieldSquareClass_pow_zmod2_add]
    have hprod :
        (∏ i : Fin n.primeFactors.card,
          (fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
            (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ ((u.2.2 + v.2.2) i).val) =
        (∏ i : Fin n.primeFactors.card,
          (fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
            (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (u.2.2 i).val) *
        (∏ i : Fin n.primeFactors.card,
          (fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
            (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (v.2.2 i).val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact fieldSquareClass_pow_zmod2_add _ (u.2.2 i) (v.2.2 i)
    rw [hprod]
    ac_rfl

/-- Real image of `pi3CandidateMul`: positive factors vanish, leaving `[-1]^ε`. -/
theorem fieldSquareClassMap_real_pi3CandidateMul (n : ℕ) (ε α : ZMod 2)
    (x : Fin n.primeFactors.card → ZMod 2) :
    fieldSquareClassMap (Rat.castHom ℝ) (pi3CandidateMul n ε α x) =
      (fieldSquareClassOf (-1 : ℝ) (by norm_num)) ^ ε.val := by
  unfold pi3CandidateMul
  rw [map_mul, map_mul, map_pow, map_pow, map_prod]
  have hneg1 := fieldSquareClassMap_of_eq (Rat.castHom ℝ)
    (a := (-1 : ℚ)) (b := (-1 : ℝ)) (by norm_num) (by norm_num) (by simp)
  have h3_eq := fieldSquareClassMap_of_eq (Rat.castHom ℝ)
    (a := ((3 : ℕ) : ℚ)) (b := (3 : ℝ)) (Nat.cast_ne_zero.mpr (by decide)) (by norm_num) (by simp)
  have h3 : fieldSquareClassMap (Rat.castHom ℝ)
      (fieldSquareClassOf ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))) = 1 := by
    rw [h3_eq]; exact fieldSquareClassOf_real_eq_one_of_pos (by norm_num)
  have hprod : (∏ i : Fin n.primeFactors.card,
      fieldSquareClassMap (Rat.castHom ℝ)
        ((fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (x i).val)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hp_pos : (0 : ℝ) < (pi3Prime n i : ℝ) := Nat.cast_pos.mpr (pi3Prime_pos n i)
    rw [map_pow, fieldSquareClassMap_of_eq (Rat.castHom ℝ)
      (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i)) hp_pos.ne' (by simp),
      fieldSquareClassOf_real_eq_one_of_pos hp_pos, one_pow]
  rw [hneg1, h3, one_pow, mul_one, hprod, mul_one]

theorem fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff (n : ℕ) (ε α : ZMod 2)
    (x : Fin n.primeFactors.card → ZMod 2) :
    fieldSquareClassMap (Rat.castHom ℝ) (pi3CandidateMul n ε α x) = 1 ↔ ε = 0 := by
  rw [fieldSquareClassMap_real_pi3CandidateMul]
  rcases zmod2_cases ε with rfl | rfl
  · change (fieldSquareClassOf (-1 : ℝ) _) ^ 0 = 1 ↔ (0 : ZMod 2) = 0
    simp
  · change (fieldSquareClassOf (-1 : ℝ) _) ^ 1 = 1 ↔ (1 : ZMod 2) = 0
    rw [pow_one]
    constructor
    · intro h1
      rw [fieldSquareClassOf_eq_one_iff] at h1
      rcases h1 with ⟨r, _, hr⟩
      linarith [sq_nonneg r]
    · intro h; exact absurd h one_ne_zero

private theorem padicValParity_ratCast_prime {ℓ q : ℕ} [Fact ℓ.Prime] (hq : q.Prime) :
    padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ])
      (fieldSquareClassOf (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero))) =
      if q = ℓ then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  rw [fieldSquareClassMap_of_eq (Rat.castHom ℚ_[ℓ])
    (Nat.cast_ne_zero.mpr hq.ne_zero)
    (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero))
    (by simp)]
  by_cases hqℓ : q = ℓ
  · subst hqℓ
    simp only [↓reduceIte, padicValParity_of]
    have hv : (((q : ℤ) : ℚ_[q])).valuation = 1 := by
      have : ((q : ℤ) : ℚ_[q]) = (q : ℚ_[q]) := Int.cast_natCast q
      rw [this, Padic.valuation_p]
    rw [hv]; rfl
  · simp only [hqℓ, ↓reduceIte]
    apply padicValParity_intCast_of_not_dvd
    intro hdvd
    have hnat : ℓ ∣ q := Int.natCast_dvd_natCast.mp hdvd
    rcases (Nat.dvd_prime hq).mp hnat with h1 | heq
    · exact (Fact.out : ℓ.Prime).ne_one h1
    · exact hqℓ heq.symm

private theorem padicValParity_ratCast_neg_one (ℓ : ℕ) [Fact ℓ.Prime] :
    padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ])
      (fieldSquareClassOf (-1 : ℚ) (by norm_num))) = 1 := by
  rw [fieldSquareClassMap_of_eq (Rat.castHom ℚ_[ℓ])
    (a := (-1 : ℚ)) (b := ((-1 : ℤ) : ℚ_[ℓ])) (by norm_num) (by norm_num) (by simp)]
  apply padicValParity_intCast_of_not_dvd
  intro hdvd
  have hnat : ℓ ∣ 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)
  exact (Fact.out : ℓ.Prime).ne_one (Nat.dvd_one.mp hnat)

theorem padicValParity_pi3CandidateMul_outside {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ3 : ℓ ≠ 3) (hℓn : ℓ ∉ n.primeFactors) (ε α : ZMod 2)
    (x : Fin n.primeFactors.card → ZMod 2) :
    padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ]) (pi3CandidateMul n ε α x)) = 1 := by
  have h3ℓ : (3 : ℕ) ≠ ℓ := hℓ3.symm
  unfold pi3CandidateMul
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    padicValParity_ratCast_neg_one, one_pow, one_mul,
    padicValParity_ratCast_prime Nat.prime_three]
  simp only [h3ℓ, ↓reduceIte, one_pow, one_mul, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hpℓ : pi3Prime n i ≠ ℓ := fun h ↦ hℓn (h ▸ pi3Prime_mem n i)
  rw [map_pow, map_pow, padicValParity_ratCast_prime (pi3Prime_prime n i)]
  simp only [hpℓ, ↓reduceIte, one_pow]

theorem padicValParity_pi3CandidateMul_three {n : ℕ} [Fact (Nat.Prime 3)]
    (hn3 : ¬(3 ∣ n)) (ε α : ZMod 2) (x : Fin n.primeFactors.card → ZMod 2) :
    padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3]) (pi3CandidateMul n ε α x)) =
      Multiplicative.ofAdd α := by
  unfold pi3CandidateMul
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    padicValParity_ratCast_neg_one, one_pow, one_mul,
    padicValParity_ratCast_prime Nat.prime_three]
  simp only [↓reduceIte, map_prod]
  have hprod : (∏ i : Fin n.primeFactors.card,
      padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
        ((fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (x i).val))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hne3 : pi3Prime n i ≠ 3 := fun h ↦
      hn3 (h ▸ Nat.dvd_of_mem_primeFactors (pi3Prime_mem n i))
    rw [map_pow, map_pow, padicValParity_ratCast_prime (pi3Prime_prime n i)]
    simp only [hne3, ↓reduceIte, one_pow]
  rw [hprod, mul_one]
  rcases zmod2_cases α with rfl | rfl <;> rfl

theorem padicValParity_pi3CandidateMul_prime {n : ℕ} (hn3 : ¬(3 ∣ n))
    (i : Fin n.primeFactors.card) [Fact (pi3Prime n i).Prime]
    (ε α : ZMod 2) (x : Fin n.primeFactors.card → ZMod 2) :
    padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[pi3Prime n i])
      (pi3CandidateMul n ε α x)) = Multiplicative.ofAdd (x i) := by
  have hi3 : (3 : ℕ) ≠ pi3Prime n i := fun h ↦
    hn3 (h ▸ Nat.dvd_of_mem_primeFactors (pi3Prime_mem n i))
  unfold pi3CandidateMul
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    padicValParity_ratCast_neg_one, one_pow, one_mul,
    padicValParity_ratCast_prime Nat.prime_three]
  simp only [hi3, ↓reduceIte, one_pow, one_mul, map_prod]
  rw [Finset.prod_eq_single i]
  · rw [map_pow, map_pow, padicValParity_ratCast_prime (pi3Prime_prime n i)]
    simp only [↓reduceIte]
    rcases zmod2_cases (x i) with hxi | hxi <;> rw [hxi] <;> rfl
  · intro j _ hji
    have hnej : pi3Prime n j ≠ pi3Prime n i := fun h ↦ hji (pi3Prime_injective n h)
    rw [map_pow, map_pow, padicValParity_ratCast_prime (pi3Prime_prime n j)]
    simp only [hnej, ↓reduceIte, one_pow]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Injectivity of `pi3CandidateHom n` whenever `¬(3 ∣ n)`. -/
theorem pi3CandidateHom_injective {n : ℕ} (hn3 : ¬(3 ∣ n)) :
    Function.Injective (pi3CandidateHom n) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨ε, α, x⟩ h0
  have hmul : pi3CandidateMul n ε α x = 1 := Additive.ofMul.injective h0
  have hα : α = 0 := by
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv := padicValParity_pi3CandidateMul_three hn3 ε α x
    rw [hmul, map_one, map_one] at hv
    exact Additive.ofMul.injective hv.symm
  have hx : x = 0 := by
    ext i
    let _ : Fact (pi3Prime n i).Prime := ⟨pi3Prime_prime n i⟩
    have hv := padicValParity_pi3CandidateMul_prime hn3 i ε α x
    rw [hmul, map_one, map_one] at hv
    exact Additive.ofMul.injective hv.symm
  have hε : ε = 0 := by
    have hr := congrArg (fieldSquareClassMap (Rat.castHom ℝ)) hmul
    rw [map_one] at hr
    exact (fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff n ε α x).mp hr
  subst hε; subst hα; subst hx; rfl

theorem pi3CandidateMul_mul (n : ℕ) (ε₁ α₁ : ZMod 2)
    (x₁ : Fin n.primeFactors.card → ZMod 2) (ε₂ α₂ : ZMod 2)
    (x₂ : Fin n.primeFactors.card → ZMod 2) :
    pi3CandidateMul n ε₁ α₁ x₁ * pi3CandidateMul n ε₂ α₂ x₂ =
      pi3CandidateMul n (ε₁ + ε₂) (α₁ + α₂) (x₁ + x₂) :=
  (Additive.ofMul.injective ((pi3CandidateHom n).map_add (ε₁, α₁, x₁) (ε₂, α₂, x₂))).symm

theorem pi3CandidateMul_injective {n : ℕ} (hn3 : ¬(3 ∣ n))
    {ε₁ α₁ : ZMod 2} {x₁ : Fin n.primeFactors.card → ZMod 2}
    {ε₂ α₂ : ZMod 2} {x₂ : Fin n.primeFactors.card → ZMod 2}
    (h : pi3CandidateMul n ε₁ α₁ x₁ = pi3CandidateMul n ε₂ α₂ x₂) :
    ε₁ = ε₂ ∧ α₁ = α₂ ∧ x₁ = x₂ := by
  have heq : pi3CandidateHom n (ε₁, α₁, x₁) = pi3CandidateHom n (ε₂, α₂, x₂) :=
    congrArg Additive.ofMul h
  have hinj := pi3CandidateHom_injective hn3 heq
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj (Prod.mk.inj hinj).2).1,
    (Prod.mk.inj (Prod.mk.inj hinj).2).2⟩

/-- Surjectivity of `pi3CandidateHom n` onto all rational square classes whose `ℓ`-adic valuation
is even at every prime `ℓ ∉ {3} ∪ n.primeFactors`. -/
theorem mem_range_pi3CandidateHom_iff {n : ℕ}
    (c : Additive (FieldSquareClass ℚ)) :
    c ∈ (pi3CandidateHom n).range ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → ℓ ∉ n.primeFactors →
        padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ]) (Additive.toMul c)) = 1 := by
  constructor
  · rintro ⟨⟨ε, α, x⟩, rfl⟩ ℓ _ hℓ3 hℓn
    exact padicValParity_pi3CandidateMul_outside hℓ3 hℓn ε α x
  · intro hval
    obtain ⟨z, hz, hc_eq⟩ : ∃ (z : ℤ) (hz : (z : ℚ) ≠ 0),
        Additive.toMul c = fieldSquareClassOf (z : ℚ) hz := by
      refine QuotientGroup.induction_on (Additive.toMul c) fun u ↦ ?_
      let q : ℚ := (u : ℚ)
      have hq0 : q ≠ 0 := Units.ne_zero u
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
      let z : ℤ := q.num * (q.den : ℤ)
      have hz0 : z ≠ 0 := mul_ne_zero hnum0 (Nat.cast_ne_zero.mpr q.pos.ne')
      have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
      refine ⟨z, hzQ, ?_⟩
      have hu_cls : (QuotientGroup.mk u : FieldSquareClass ℚ) = fieldSquareClassOf q hq0 := by
        unfold fieldSquareClassOf; congr 1; exact Units.ext rfl
      rw [hu_cls]
      have hq_eq : q = (z : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
        dsimp [z]
        conv_lhs => rw [← Rat.num_div_den q]
        push_cast
        field_simp [hden0]
      have hcongr : fieldSquareClassOf q hq0 =
          fieldSquareClassOf ((z : ℚ) * ((q.den : ℚ)⁻¹) ^ 2)
            (mul_ne_zero hzQ (pow_ne_zero 2 (inv_ne_zero hden0))) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hq_eq
      rw [hcongr, fieldSquareClassOf_mul hzQ (pow_ne_zero 2 (inv_ne_zero hden0)),
        fieldSquareClassOf_sq (inv_ne_zero hden0), mul_one]
    have hz_int : z ≠ 0 := Int.cast_ne_zero.mp hz
    have hm_ne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz_int
    have hm_even : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∉ n.primeFactors →
        Even (padicValNat ℓ z.natAbs) := by
      intro ℓ hℓp hℓ3 hℓn
      let _ : Fact ℓ.Prime := ⟨hℓp⟩
      have hv := hval ℓ hℓ3 hℓn
      rw [hc_eq, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[ℓ]) hz
        (Int.cast_ne_zero.mpr hz_int) (by simp),
        padicValParity_of, Padic.valuation_intCast] at hv
      have hv0 : (((padicValInt ℓ z : ℕ) : ℤ) : ZMod 2) = 0 := Additive.ofMul.injective hv
      have hdvd2 : (2 : ℤ) ∣ ((padicValNat ℓ z.natAbs : ℕ) : ℤ) := by
        have : padicValInt ℓ z = padicValNat ℓ z.natAbs := rfl
        rw [this] at hv0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hv0
      exact even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp hdvd2)
    have hnat_mem : ∀ m : ℕ, ∀ hm0 : m ≠ 0,
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∉ n.primeFactors → Even (padicValNat ℓ m)) →
        Additive.ofMul (fieldSquareClassOf (m : ℚ) (Nat.cast_ne_zero.mpr hm0)) ∈
          (pi3CandidateHom n).range := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm0 hmev
        by_cases hm1 : m = 1
        · subst hm1
          have h1 : fieldSquareClassOf ((1 : ℕ) : ℚ) (by norm_num) = 1 := by
            rw [fieldSquareClassOf_eq_one_iff]
            exact ⟨1, one_ne_zero, by norm_num⟩
          rw [h1]
          exact zero_mem _
        · let p := m.minFac
          have hp_prime : p.Prime := Nat.minFac_prime hm1
          have hp_dvd : p ∣ m := Nat.minFac_dvd m
          let _ : Fact p.Prime := ⟨hp_prime⟩
          by_cases hp_in : p = 3 ∨ p ∈ n.primeFactors
          · let m' := m / p
            have hm_eq : p * m' = m := Nat.mul_div_cancel' hp_dvd
            have hm'0 : m' ≠ 0 := fun h0 ↦ hm0 (by rw [← hm_eq, h0, mul_zero])
            have hm'_lt : m' < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp_prime.one_lt
            have hm'_ev : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∉ n.primeFactors →
                Even (padicValNat ℓ m') := by
              intro ℓ hℓp hℓ3 hℓn
              let _ : Fact ℓ.Prime := ⟨hℓp⟩
              have hℓ_ne_p : ℓ ≠ p := by
                rintro rfl
                exact hp_in.elim hℓ3 hℓn
              have hadd : padicValNat ℓ m = padicValNat ℓ p + padicValNat ℓ m' := by
                rw [← hm_eq, padicValNat.mul hp_prime.ne_zero hm'0]
              have hp0 : padicValNat ℓ p = 0 :=
                padicValNat.eq_zero_of_not_dvd fun h ↦
                  hℓ_ne_p ((Nat.dvd_prime hp_prime).mp h |>.resolve_left hℓp.ne_one)
              rw [hp0, zero_add] at hadd
              rw [← hadd]
              exact hmev ℓ hℓp hℓ3 hℓn
            have hp_mem : Additive.ofMul
                (fieldSquareClassOf (p : ℚ) (Nat.cast_ne_zero.mpr hp_prime.ne_zero)) ∈
                (pi3CandidateHom n).range := by
              rcases hp_in with hp3 | hpn
              · refine ⟨(0, 1, 0), ?_⟩
                change Additive.ofMul (pi3CandidateMul n 0 1 0) = _
                congr 1
                unfold pi3CandidateMul
                have h0 : (0 : ZMod 2).val = 0 := rfl
                have h1 : (1 : ZMod 2).val = 1 := rfl
                simp only [Pi.zero_apply, h0, h1, pow_zero, pow_one, one_mul,
                  Finset.prod_const_one, mul_one]
                unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
                exact_mod_cast hp3.symm
              · let idx : Fin n.primeFactors.card := (pi3IdxEquiv n).symm ⟨p, hpn⟩
                refine ⟨(0, 0, Pi.single idx 1), ?_⟩
                change Additive.ofMul (pi3CandidateMul n 0 0 (Pi.single idx 1)) = _
                congr 1
                unfold pi3CandidateMul
                have h0 : (0 : ZMod 2).val = 0 := rfl
                have h1 : (1 : ZMod 2).val = 1 := rfl
                rw [h0, pow_zero, one_mul, pow_zero, one_mul, Finset.prod_eq_single idx]
                · rw [Pi.single_eq_same, h1, pow_one]
                  have hidx : pi3Prime n idx = p := by
                    dsimp [pi3Prime, idx]
                    rw [Equiv.apply_symm_apply]
                  unfold fieldSquareClassOf; congr 1; apply Units.ext; simp [hidx]
                · intro j _ hji
                  rw [Pi.single_eq_of_ne hji, h0, pow_zero]
                · intro h; exact (h (Finset.mem_univ idx)).elim
            have hm'_mem := ih m' hm'_lt hm'0 hm'_ev
            have hdecomp : fieldSquareClassOf (m : ℚ) (Nat.cast_ne_zero.mpr hm0) =
                fieldSquareClassOf (p : ℚ) (Nat.cast_ne_zero.mpr hp_prime.ne_zero) *
                  fieldSquareClassOf (m' : ℚ) (Nat.cast_ne_zero.mpr hm'0) := by
              rw [← fieldSquareClassOf_mul]
              unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
              exact_mod_cast hm_eq.symm
            rw [hdecomp]
            exact add_mem hp_mem hm'_mem
          · push Not at hp_in
            have hev_p : Even (padicValNat p m) := hmev p hp_prime hp_in.1 hp_in.2
            have hne0_p : padicValNat p m ≠ 0 := (dvd_iff_padicValNat_ne_zero hm0).mp hp_dvd
            have hge2 : 2 ≤ padicValNat p m := by
              rcases hev_p with ⟨k, hk⟩; omega
            have hdvd_sq : p ^ 2 ∣ m :=
              dvd_trans (pow_dvd_pow p hge2) pow_padicValNat_dvd
            let m' := m / (p ^ 2)
            have hm_eq : p ^ 2 * m' = m := Nat.mul_div_cancel' hdvd_sq
            have hm'0 : m' ≠ 0 := fun h0 ↦ hm0 (by rw [← hm_eq, h0, mul_zero])
            have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp_prime.two_le]
            have hm'_lt : m' < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp2_gt1
            have hm'_ev : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∉ n.primeFactors →
                Even (padicValNat ℓ m') := by
              intro ℓ hℓp hℓ3 hℓn
              let _ : Fact ℓ.Prime := ⟨hℓp⟩
              have hadd : padicValNat ℓ m = padicValNat ℓ (p ^ 2) + padicValNat ℓ m' := by
                rw [← hm_eq, padicValNat.mul (pow_ne_zero 2 hp_prime.ne_zero) hm'0]
              by_cases hℓp_eq : ℓ = p
              · rw [hℓp_eq, padicValNat.prime_pow] at hadd
                rcases hmev ℓ hℓp hℓ3 hℓn with ⟨k, hk⟩
                rw [hℓp_eq] at hk ⊢
                refine ⟨k - 1, ?_⟩; omega
              · have hp0 : padicValNat ℓ (p ^ 2) = 0 := by
                  rw [sq, padicValNat.mul hp_prime.ne_zero hp_prime.ne_zero,
                    padicValNat.eq_zero_of_not_dvd (fun h ↦
                      hℓp_eq ((Nat.dvd_prime hp_prime).mp h |>.resolve_left hℓp.ne_one))]
                rw [hp0, zero_add] at hadd
                rw [← hadd]
                exact hmev ℓ hℓp hℓ3 hℓn
            have hm'_mem := ih m' hm'_lt hm'0 hm'_ev
            have hdecomp : fieldSquareClassOf (m : ℚ) (Nat.cast_ne_zero.mpr hm0) =
                fieldSquareClassOf (m' : ℚ) (Nat.cast_ne_zero.mpr hm'0) := by
              have hc1 : fieldSquareClassOf (m : ℚ) (Nat.cast_ne_zero.mpr hm0) =
                  fieldSquareClassOf ((p : ℚ) ^ 2 * (m' : ℚ))
                    (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
                      (Nat.cast_ne_zero.mpr hm'0)) := by
                unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
                exact_mod_cast hm_eq.symm
              rw [hc1, fieldSquareClassOf_mul
                (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
                (Nat.cast_ne_zero.mpr hm'0),
                fieldSquareClassOf_sq (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_mul]
            rw [hdecomp]
            exact hm'_mem
    have hpos_mem := hnat_mem z.natAbs hm_ne hm_even
    have hc_of : c = Additive.ofMul (fieldSquareClassOf (z : ℚ) hz) :=
      Additive.toMul.injective hc_eq
    rw [hc_of]
    rcases Int.natAbs_eq z with hpos | hneg
    · have hcongr : fieldSquareClassOf (z : ℚ) hz =
          fieldSquareClassOf ((z.natAbs : ℕ) : ℚ) (Nat.cast_ne_zero.mpr hm_ne) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
        conv_lhs => rw [hpos]
        exact Int.cast_natCast z.natAbs
      rw [hcongr]; exact hpos_mem
    · have hneg1_mem : Additive.ofMul (fieldSquareClassOf (-1 : ℚ) (by norm_num)) ∈
          (pi3CandidateHom n).range := by
        refine ⟨(1, 0, 0), ?_⟩
        change Additive.ofMul (pi3CandidateMul n 1 0 0) = _
        congr 1; unfold pi3CandidateMul
        have h0 : (0 : ZMod 2).val = 0 := rfl
        have h1 : (1 : ZMod 2).val = 1 := rfl
        simp [h0, h1]
      have hcongr : fieldSquareClassOf (z : ℚ) hz =
          fieldSquareClassOf (-1 : ℚ) (by norm_num) *
            fieldSquareClassOf ((z.natAbs : ℕ) : ℚ) (Nat.cast_ne_zero.mpr hm_ne) := by
        rw [← fieldSquareClassOf_mul]
        unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
        ring
      rw [hcongr]
      exact add_mem hneg1_mem hpos_mem

/-! ## Section 3: Mod-`4` `2`-Adic Invariant, Quadratic Character Bit, and Graph Laplacian -/

theorem padicTwoUnitMod4_pi3CandidateMul [Fact (Nat.Prime 2)] {h n : ℕ}
    (hn : AdmissiblePi3 h n) (ε α : ZMod 2) (x : Fin n.primeFactors.card → ZMod 2) :
    padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (pi3CandidateMul n ε α x)) =
      if ε + α = 0 then 1 else 3 := by
  unfold pi3CandidateMul
  rw [map_mul, map_mul, padicTwoUnitMod4_mul, padicTwoUnitMod4_mul]
  have hneg1 : padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
      ((fieldSquareClassOf (-1 : ℚ) (by norm_num)) ^ ε.val)) =
      if ε = 0 then 1 else 3 := by
    rcases zmod2_cases ε with rfl | rfl
    · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 0)) = _
      rw [pow_zero, map_one, padicTwoUnitMod4_one]; rfl
    · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 1)) = _
      rw [pow_one, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[2])
        (a := (-1 : ℚ)) (b := ((-1 : ℤ) : ℚ_[2])) (by norm_num) (by norm_num) (by simp),
        padicTwoUnitMod4_intCast_of_odd (by norm_num)]
      rfl
  have h3 : padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
      ((fieldSquareClassOf ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))) ^ α.val)) =
      if α = 0 then 1 else 3 := by
    rcases zmod2_cases α with rfl | rfl
    · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 0)) = _
      rw [pow_zero, map_one, padicTwoUnitMod4_one]; rfl
    · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 1)) = _
      rw [pow_one, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[2])
        (Nat.cast_ne_zero.mpr (by decide)) (b := ((3 : ℤ) : ℚ_[2])) (by norm_num) (by simp),
        padicTwoUnitMod4_intCast_of_odd (by norm_num)]
      rfl
  have hprod : ∀ s : Finset (Fin n.primeFactors.card),
      padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
        (∏ i ∈ s, (fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (x i).val)) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one, padicTwoUnitMod4_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, padicTwoUnitMod4_mul, ih, mul_one]
      rcases zmod2_cases (x i) with hxi | hxi <;> rw [hxi]
      · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 0)) = 1
        rw [pow_zero, map_one, padicTwoUnitMod4_one]
      · change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) (_ ^ 1)) = 1
        have hp_odd : ¬((2 : ℤ) ∣ (pi3Prime n i : ℤ)) := by
          have h4 := hn.prime_mod_four (pi3Prime_mem n i); omega
        rw [pow_one, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[2])
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))
          (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) (by simp),
          padicTwoUnitMod4_intCast_of_odd hp_odd, Int.cast_natCast]
        have h4 := hn.prime_mod_four (pi3Prime_mem n i)
        have hdiv : pi3Prime n i = 4 * (pi3Prime n i / 4) + pi3Prime n i % 4 :=
          (Nat.div_add_mod (pi3Prime n i) 4).symm
        conv_lhs => rw [hdiv, h4]
        push_cast
        have h40 : (4 : ZMod 4) = 0 := rfl
        rw [h40, zero_mul, zero_add]
  rw [hneg1, h3, hprod Finset.univ, mul_one]
  rcases zmod2_cases ε with rfl | rfl <;> rcases zmod2_cases α with rfl | rfl <;>
    (simp [show (1 : ZMod 2) + 1 = 0 from rfl]; try rfl)

/-- Homomorphism `FieldSquareClass (ZMod p) →* Multiplicative (ZMod 2)` induced by
`quadraticChar (ZMod p)`. -/
noncomputable def zmodQuadBit (p : ℕ) [Fact p.Prime] :
    FieldSquareClass (ZMod p) →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (fieldSquareSubgroup (ZMod p))
    { toFun := fun u : (ZMod p)ˣ ↦
        if quadraticChar (ZMod p) (u : ZMod p) = 1 then 1
        else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by
        simp [map_one]
      map_mul' := fun u v ↦ by
        have hdich : ∀ w : (ZMod p)ˣ,
            quadraticChar (ZMod p) (w : ZMod p) = 1 ∨
              quadraticChar (ZMod p) (w : ZMod p) = -1 := by
          intro w
          have hcast : (((w : ZMod p).val : ℤ) : ZMod p) = (w : ZMod p) := by
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hne : (((w : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
            rw [hcast]; exact Units.ne_zero w
          have hleg := legendreSym.eq_one_or_neg_one (p := p) hne
          simpa only [legendreSym, hcast] using hleg
        change (if quadraticChar (ZMod p) ((u : ZMod p) * (v : ZMod p)) = 1 then 1
          else Multiplicative.ofAdd (1 : ZMod 2)) = _
        rw [map_mul]
        rcases hdich u with hu | hu <;> rcases hdich v with hv | hv <;>
          simp [hu, hv]
        rfl }
    (by
      rintro _ ⟨w, rfl⟩
      change (if quadraticChar (ZMod p) (((w ^ 2 : (ZMod p)ˣ) : ZMod p)) = 1 then 1
        else Multiplicative.ofAdd (1 : ZMod 2)) = 1
      have hcast : (((w : ZMod p).val : ℤ) : ZMod p) = (w : ZMod p) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hne : (((w : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        rw [hcast]; exact Units.ne_zero w
      have hleg := legendreSym.eq_one_or_neg_one (p := p) hne
      have hdich : quadraticChar (ZMod p) (w : ZMod p) = 1 ∨
          quadraticChar (ZMod p) (w : ZMod p) = -1 := by
        simpa only [legendreSym, hcast] using hleg
      have hsq : (((w ^ 2 : (ZMod p)ˣ) : ZMod p)) = (w : ZMod p) ^ 2 := by simp [sq]
      rw [hsq, map_pow]
      rcases hdich with hw | hw <;> simp [hw])

theorem zmodQuadBit_of {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    zmodQuadBit p (fieldSquareClassOf a ha) =
      if quadraticChar (ZMod p) a = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2) := rfl

theorem zmodQuadBit_eq_one_iff {p : ℕ} [Fact p.Prime] (c : FieldSquareClass (ZMod p)) :
    zmodQuadBit p c = 1 ↔ c = 1 := by
  refine QuotientGroup.induction_on c fun u ↦ ?_
  have hne : (u : ZMod p) ≠ 0 := Units.ne_zero u
  have hc : (QuotientGroup.mk u : FieldSquareClass (ZMod p)) =
      fieldSquareClassOf (u : ZMod p) hne := by
    unfold fieldSquareClassOf; congr 1; exact Units.ext rfl
  rw [hc, zmodQuadBit_of, fieldSquareClassOf_eq_one_iff]
  split_ifs with hq
  · simp only [true_iff]
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hne).mp hq
    refine ⟨r, ?_, by rw [sq, ← hr]⟩
    intro hr0; rw [hr0, mul_zero] at hr; exact hne hr
  · constructor
    · intro h
      exfalso
      exact one_ne_zero (Additive.ofMul.injective h)
    · rintro ⟨r, _, hr⟩
      exfalso
      exact hq ((quadraticChar_one_iff_isSquare hne).mpr ⟨r, by rw [← sq, hr]⟩)

theorem zmodQuadBit_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (zmodQuadBit p) := by
  rw [injective_iff_map_eq_one]
  exact fun c hc ↦ (zmodQuadBit_eq_one_iff c).mp hc

/-- `p`-adic unit quadratic character bit `FieldSquareClass ℚ_[p] →* Multiplicative (ZMod 2)`. -/
noncomputable def padicQuadBit (p : ℕ) [Fact p.Prime] :
    FieldSquareClass ℚ_[p] →* Multiplicative (ZMod 2) :=
  (zmodQuadBit p).comp padicUnitClassHom

theorem padicQuadBit_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : ¬((p : ℤ) ∣ k)) :
    padicQuadBit p (fieldSquareClassOf (k : ℚ_[p]) (by
      intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _))) =
      if jacobiSym k p = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2) := by
  unfold padicQuadBit
  rw [MonoidHom.comp_apply, padicUnitClassHom_intCast_of_not_dvd hk, zmodQuadBit_of]
  have hlj : quadraticChar (ZMod p) (k : ZMod p) = jacobiSym k p :=
    jacobiSym.legendreSym.to_jacobiSym p k
  rw [hlj]

theorem padicQuadBit_self_prime (p : ℕ) [Fact p.Prime] :
    padicQuadBit p (fieldSquareClassOf (p : ℚ_[p])
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hunit : (padicUnit (p : ℚ_[p]) hp0 : ℤ_[p]) = 1 := by
    apply Subtype.ext
    rw [padicUnit_coe_eq, Padic.valuation_p, zpow_neg_one, mul_inv_cancel₀ hp0]
    rfl
  unfold padicQuadBit
  rw [MonoidHom.comp_apply, padicUnitClassHom_of]
  have hc : fieldSquareClassOf (PadicInt.toZMod (padicUnit (p : ℚ_[p]) hp0 : ℤ_[p]))
      (padicInt_toZMod_padicUnit_ne_zero hp0) = 1 := by
    rw [fieldSquareClassOf_eq_one_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, hunit, map_one]
  rw [hc, map_one]

theorem fieldSquareClass_padic_odd_neg_one_of_mod_four {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    fieldSquareClassOf (-1 : ℚ_[p]) (by norm_num) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_not_dvd : ¬((p : ℤ) ∣ (-1 : ℤ)) := by
    intro h
    have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hnat)
  have hp_zmod_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦
    hp_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp h0)
  have hc : fieldSquareClassOf (-1 : ℚ_[p]) (by norm_num) =
      fieldSquareClassOf ((-1 : ℤ) : ℚ_[p]) (by norm_num) := by
    unfold fieldSquareClassOf; congr 1
  rw [hc, fieldSquareClass_padic_odd_eq_one_iff hp2]
  refine ⟨padicValParity_intCast_of_not_dvd hp_not_dvd, ?_⟩
  rw [padicUnitClassHom_intCast_of_not_dvd hp_not_dvd, fieldSquareClassOf_eq_one_iff]
  have hsq : IsSquare ((-1 : ℤ) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  rcases hsq with ⟨r, hr⟩
  refine ⟨r, ?_, by rw [sq, ← hr]⟩
  intro hr0; rw [hr0, mul_zero] at hr
  exact hp_zmod_ne hr

/-- `𝔽₂`-Legendre Laplacian `L(n)` on `Fin n.primeFactors.card` for `n ∈ S(∞, h)`. -/
noncomputable def pi3Laplacian (n : ℕ) :
    Matrix (Fin n.primeFactors.card) (Fin n.primeFactors.card) (ZMod 2) :=
  fun i j ↦
    if i = j then
      ∑ r ∈ Finset.univ.erase i,
        (if jacobiSym (pi3Prime n r : ℤ) (pi3Prime n i) = 1 then (0 : ZMod 2) else 1)
    else
      if jacobiSym (pi3Prime n j : ℤ) (pi3Prime n i) = 1 then 0 else 1

/-- Characteristic vector `t(n)_i = 1_{J(3 | p_i) = -1}` on `Fin n.primeFactors.card`. -/
noncomputable def pi3ThreeVec (n : ℕ) : Fin n.primeFactors.card → ZMod 2 :=
  fun i ↦ if jacobiSym 3 (pi3Prime n i) = 1 then 0 else 1

theorem pi3Laplacian_isSymm {h n : ℕ} (hn : AdmissiblePi3 h n) :
    (pi3Laplacian n).IsSymm := by
  ext i j
  dsimp [Matrix.transpose_apply, pi3Laplacian]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hp_i4 : pi3Prime n i % 4 = 1 := hn.prime_mod_four (pi3Prime_mem n i)
    have hp_j_odd : Odd (pi3Prime n j) := by
      have h4 := hn.prime_mod_four (pi3Prime_mem n j)
      exact Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hp_i4 hp_j_odd]

theorem pi3Laplacian_mulVec_one (n : ℕ) :
    (pi3Laplacian n).mulVec (fun _ ↦ 1) = 0 := by
  ext i
  change ∑ j : Fin n.primeFactors.card, pi3Laplacian n i j * 1 = 0
  simp only [mul_one]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : pi3Laplacian n i i =
      ∑ r ∈ Finset.univ.erase i, pi3Laplacian n i r := by
    dsimp [pi3Laplacian]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : i ≠ r := (Finset.ne_of_mem_erase hr).symm
    simp only [hne, ↓reduceIte]
  rw [hdiag, zmod2_add_self]

theorem sum_pi3Laplacian_mulVec_eq_zero {h n : ℕ} (hn : AdmissiblePi3 h n)
    (x : Fin n.primeFactors.card → ZMod 2) :
    ∑ i : Fin n.primeFactors.card, (pi3Laplacian n).mulVec x i = 0 := by
  change ∑ i : Fin n.primeFactors.card,
    ∑ j : Fin n.primeFactors.card, pi3Laplacian n i j * x j = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol : (∑ i : Fin n.primeFactors.card, pi3Laplacian n i j * x j) =
      (∑ i : Fin n.primeFactors.card, pi3Laplacian n j i) * x j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : pi3Laplacian n i j = pi3Laplacian n j i := by
      have := congrFun (congrFun (pi3Laplacian_isSymm hn).eq j) i
      exact this
    rw [hsym]
  rw [hcol]
  have hrow0 : ∑ i : Fin n.primeFactors.card, pi3Laplacian n j i = 0 := by
    have := congrFun (pi3Laplacian_mulVec_one n) j
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using this
  rw [hrow0, zero_mul]

private theorem zmod2_jacobi_three_mul {a b : ℕ} (ha : ¬(3 ∣ a)) (hb : ¬(3 ∣ b)) :
    (if jacobiSym 3 (a * b) = 1 then (0 : ZMod 2) else 1) =
      (if jacobiSym 3 a = 1 then 0 else 1) + (if jacobiSym 3 b = 1 then 0 else 1) := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero 3)
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero 3)
  have hga : Int.gcd 3 (a : ℤ) = 1 :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ha
  have hgb : Int.gcd 3 (b : ℤ) = 1 :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hb
  rw [jacobiSym.mul_right' 3 ha0 hb0]
  rcases jacobiSym.eq_one_or_neg_one hga with hva | hva <;>
    rcases jacobiSym.eq_one_or_neg_one hgb with hvb | hvb <;>
    simp [hva, hvb]
  rfl

theorem sum_pi3ThreeVec_eq {h n : ℕ} (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    ∑ i : Fin n.primeFactors.card, pi3ThreeVec n i =
      if h = 5 then 1 else 0 := by
  have hprod_rel : ∀ s : Finset (Fin n.primeFactors.card),
      (∑ i ∈ s, pi3ThreeVec n i) =
        if jacobiSym 3 (∏ i ∈ s, pi3Prime n i) = 1 then 0 else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [jacobiSym.one_right]
    | @insert i s hi ih =>
      have hnot_i : ¬(3 ∣ pi3Prime n i) := fun hdvd ↦
        hn.prime_ne_three (pi3Prime_mem n i)
          (((Nat.dvd_prime (pi3Prime_prime n i)).mp hdvd).resolve_left (by decide)).symm
      have hnot_s : ¬(3 ∣ ∏ j ∈ s, pi3Prime n j) := by
        intro hdvd
        obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd Nat.prime_three.prime hdvd
        exact hn.prime_ne_three (pi3Prime_mem n j)
          (((Nat.dvd_prime (pi3Prime_prime n j)).mp hj).resolve_left (by decide)).symm
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zmod2_jacobi_three_mul hnot_i hnot_s, ← ih]
      rfl
  rw [hprod_rel Finset.univ, prod_pi3Prime_eq hn.1]
  have hn_mod4 : n % 4 = 1 := by
    have hmod := hn.2.1
    rcases hh with rfl | rfl <;> omega
  have hqr : jacobiSym 3 n = jacobiSym (n : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hn_mod4
  rw [hqr, jacobiSym.mod_left]
  rcases hh with rfl | rfl
  · have hmod3 : (n : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      have := hn.2.1; omega
    rw [hmod3, jacobi_two_three]
    simp
  · have hmod3 : (n : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
      have := hn.2.1; omega
    rw [hmod3, jacobi_one_three]
    simp

/-! ## Section 4: Adelic Group Isomorphisms, Rank-Shift Theorem, and `2`-Selmer Parity -/

private theorem padicQuadBit_pi3CandidateMul_zero_zero {h n : ℕ} (_hn : AdmissiblePi3 h n)
    (i : Fin n.primeFactors.card) [Fact (pi3Prime n i).Prime]
    (x : Fin n.primeFactors.card → ZMod 2) :
    padicQuadBit (pi3Prime n i)
      (fieldSquareClassMap (Rat.castHom ℚ_[pi3Prime n i]) (pi3CandidateMul n 0 0 x)) =
      Multiplicative.ofAdd
        (∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * x j) := by
  unfold pi3CandidateMul
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [h0, pow_zero, one_mul, pow_zero, one_mul, map_prod, map_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hself : padicQuadBit (pi3Prime n i) (fieldSquareClassMap (Rat.castHom ℚ_[pi3Prime n i])
      ((fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
        (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (x i).val)) = 1 := by
    rw [map_pow, map_pow, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[pi3Prime n i])
      (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))
      (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i)) (by simp),
      padicQuadBit_self_prime, one_pow]
  rw [hself, one_mul]
  have hrest : ∀ s : Finset (Fin n.primeFactors.card), i ∉ s →
      (∏ j ∈ s, padicQuadBit (pi3Prime n i) (fieldSquareClassMap (Rat.castHom ℚ_[pi3Prime n i])
        ((fieldSquareClassOf ((pi3Prime n j : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n j))) ^ (x j).val))) =
        Multiplicative.ofAdd (∑ j ∈ s, pi3Laplacian n i j * x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert j s hj ih =>
      intro hi_not
      have hij : i ≠ j := fun h ↦ hi_not (h ▸ Finset.mem_insert_self j s)
      have hi_s : i ∉ s := fun h ↦ hi_not (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ofAdd_add, ih hi_s]
      congr 1
      have hnot_dvd : ¬(((pi3Prime n i : ℕ) : ℤ) ∣ ((pi3Prime n j : ℕ) : ℤ)) := by
        intro hdvd
        have hnat : pi3Prime n i ∣ pi3Prime n j := Int.natCast_dvd_natCast.mp hdvd
        rcases (Nat.dvd_prime (pi3Prime_prime n j)).mp hnat with h1 | heq
        · exact (pi3Prime_prime n i).ne_one h1
        · exact hij (pi3Prime_injective n heq)
      rw [map_pow, map_pow, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[pi3Prime n i])
        (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n j))
        (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n j))) (by simp),
        padicQuadBit_intCast_of_not_dvd hnot_dvd]
      have hLij : pi3Laplacian n i j =
          if jacobiSym (pi3Prime n j : ℤ) (pi3Prime n i) = 1 then 0 else 1 := by
        dsimp [pi3Laplacian]; simp [hij]
      rw [hLij]
      rcases zmod2_cases (x j) with hxj | hxj <;> rw [hxj] <;>
        by_cases hjac : jacobiSym (pi3Prime n j : ℤ) (pi3Prime n i) = 1 <;>
        (simp [hjac]; try rfl)
  exact hrest (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)

private theorem padicQuadBit_three_pi3CandidateMul_zero_zero {h n : ℕ}
    [Fact (Nat.Prime 3)] (hn : AdmissiblePi3 h n)
    (y : Fin n.primeFactors.card → ZMod 2) :
    padicQuadBit 3
      (fieldSquareClassMap (Rat.castHom ℚ_[3]) (pi3CandidateMul n 0 0 y)) =
      Multiplicative.ofAdd (∑ i : Fin n.primeFactors.card, pi3ThreeVec n i * y i) := by
  unfold pi3CandidateMul
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [h0, pow_zero, one_mul, pow_zero, one_mul, map_prod, map_prod]
  have hrel : ∀ s : Finset (Fin n.primeFactors.card),
      (∏ i ∈ s, padicQuadBit 3 (fieldSquareClassMap (Rat.castHom ℚ_[3])
        ((fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
          (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) ^ (y i).val))) =
        Multiplicative.ofAdd (∑ i ∈ s, pi3ThreeVec n i * y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ofAdd_add, ih]
      congr 1
      have hnot3 : ¬((3 : ℤ) ∣ ((pi3Prime n i : ℕ) : ℤ)) := by
        intro hdvd
        have hnat : 3 ∣ pi3Prime n i := Int.natCast_dvd_natCast.mp hdvd
        exact hn.prime_ne_three (pi3Prime_mem n i)
          (((Nat.dvd_prime (pi3Prime_prime n i)).mp hnat).resolve_left (by decide)).symm
      rw [map_pow, map_pow, fieldSquareClassMap_of_eq (Rat.castHom ℚ_[3])
        (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))
        (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) (by simp),
        padicQuadBit_intCast_of_not_dvd hnot3]
      have hp4 : pi3Prime n i % 4 = 1 := hn.prime_mod_four (pi3Prime_mem n i)
      have hqr : jacobiSym (pi3Prime n i : ℤ) 3 = jacobiSym 3 (pi3Prime n i) :=
        jacobiSym.quadratic_reciprocity_one_mod_four hp4 (by decide : Odd 3)
      rw [hqr]
      dsimp [pi3ThreeVec]
      rcases zmod2_cases (y i) with hyi | hyi <;> rw [hyi] <;>
        by_cases hjac : jacobiSym 3 (pi3Prime n i) = 1 <;>
        (simp [hjac]; try rfl)
  exact hrel Finset.univ

private theorem fieldSquareClassOf_nat_eq_pi3CandidateMul_all_one {n : ℕ}
    (hn0 : n ≠ 0) (hsq : Squarefree n) :
    fieldSquareClassOf (n : ℚ) (Nat.cast_ne_zero.mpr hn0) =
      pi3CandidateMul n 0 0 (fun _ ↦ 1) := by
  unfold pi3CandidateMul
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [h0, h1, pow_zero, pow_one, one_mul]
  have hprod_eq := prod_pi3Prime_eq hsq
  have haux : ∀ s : Finset (Fin n.primeFactors.card),
      (∏ i ∈ s, fieldSquareClassOf ((pi3Prime n i : ℕ) : ℚ)
        (Nat.cast_ne_zero.mpr (pi3Prime_ne_zero n i))) =
      fieldSquareClassOf ((∏ i ∈ s, pi3Prime n i : ℕ) : ℚ)
        (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pi3Prime_ne_zero n i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      symm
      rw [fieldSquareClassOf_eq_one_iff]
      exact ⟨1, one_ne_zero, by norm_num⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, ← fieldSquareClassOf_mul]
      unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
      rw [Finset.prod_insert hi, Nat.cast_mul]
  rw [haux Finset.univ]
  unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp
  exact_mod_cast hprod_eq.symm

/-- Core adelic equivalence on the `(ε₁, α₁, ε₂, α₂) = (0, 0, 0, 0)` slice:
for both `m = +(n : ℤ)` and `m = -(n : ℤ)`, `(pi3CandidateHom n (0, 0, x), pi3CandidateHom n (0, 0, y))`
belongs to `Selmer2 hm` if and only if `(x, y) ∈ selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)`. -/
theorem pi3Candidate_zero_mem_selmer2_iff {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) {m : ℤ} (hm_cases : m = (n : ℤ) ∨ m = -(n : ℤ))
    (hm : m ≠ 0) (x y : Fin n.primeFactors.card → ZMod 2) :
    (Additive.ofMul (pi3CandidateMul n 0 0 x, pi3CandidateMul n 0 0 y) :
      Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) ∈ Selmer2 hm ↔
      (x, y) ∈ selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n) := by
  have hn3 : ¬(3 ∣ n) := hn.not_dvd_three hh
  have hn0 : n ≠ 0 := hn.ne_zero hh
  have hm3 : ¬((3 : ℤ) ∣ m) := by
    rcases hm_cases with rfl | rfl
    · exact fun hdvd ↦ hn3 (Int.natCast_dvd_natCast.mp hdvd)
    · exact fun hdvd ↦ hn3 (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd))
  let c : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
    Additive.ofMul (pi3CandidateMul n 0 0 x, pi3CandidateMul n 0 0 y)
  have hm_padic_class : ∀ (i : Fin n.primeFactors.card) [Fact (pi3Prime n i).Prime] (s : ℤ),
      (s = m ∨ s = -m) →
      ∀ hs0 : (s : ℚ_[pi3Prime n i]) ≠ 0,
      fieldSquareClassOf (s : ℚ_[pi3Prime n i]) hs0 =
        fieldSquareClassMap (Rat.castHom ℚ_[pi3Prime n i])
          (pi3CandidateMul n 0 0 (fun _ ↦ 1)) := by
    intro i _ s hs hs0
    have hs_eq : s = (n : ℤ) ∨ s = -(n : ℤ) := by
      rcases hm_cases with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
    rw [← fieldSquareClassOf_nat_eq_pi3CandidateMul_all_one hn0 hn.1,
      fieldSquareClassMap_of_eq (Rat.castHom ℚ_[pi3Prime n i])
        (Nat.cast_ne_zero.mpr hn0) (Nat.cast_ne_zero.mpr hn0) (by simp)]
    rcases hs_eq with rfl | rfl
    · unfold fieldSquareClassOf; congr 1
    · have hp4 := hn.prime_mod_four (pi3Prime_mem n i)
      have hneg1 := fieldSquareClass_padic_odd_neg_one_of_mod_four (p := pi3Prime n i) hp4
      have hcongr : fieldSquareClassOf ((-(n : ℤ) : ℤ) : ℚ_[pi3Prime n i]) hs0 =
          fieldSquareClassOf (-1 : ℚ_[pi3Prime n i]) (by norm_num) *
            fieldSquareClassOf (n : ℚ_[pi3Prime n i]) (Nat.cast_ne_zero.mpr hn0) := by
        rw [← fieldSquareClassOf_mul]
        unfold fieldSquareClassOf; congr 1; apply Units.ext; simp
      rw [hcongr, hneg1, one_mul]
  have hram_iff : ∀ (i : Fin n.primeFactors.card) [Fact (pi3Prime n i).Prime],
      pi3LocalMap (Rat.castHom ℚ_[pi3Prime n i]) c ∈
        (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[pi3Prime n i]) hm)).range ↔
      ((pi3Laplacian n).mulVec x i + pi3ThreeVec n i * y i = 0 ∧
       (pi3Laplacian n).mulVec y i = 0) := by
    intro i _
    let p := pi3Prime n i
    have hp2 : p ≠ 2 := hn.prime_ne_two (pi3Prime_mem n i)
    have hp3 : p ≠ 3 := hn.prime_ne_three (pi3Prime_mem n i)
    have hvm : padicValInt p m = 1 := by
      rcases hm_cases with rfl | rfl
      · exact hn.padicValInt_pos_eq_one (pi3Prime_mem n i)
      · exact hn.padicValInt_neg_eq_one (pi3Prime_mem n i)
    rw [mem_range_pi3KummerHom_padic_ramified hp2 hp3 hm hvm]
    let hm6 := six_mul_cast_ne_zero (K := ℚ_[p]) hm
    have hval_cx : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 x)) = Multiplicative.ofAdd (x i) :=
      padicValParity_pi3CandidateMul_prime hn3 i 0 0 x
    have hval_cy : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 y)) = Multiplicative.ofAdd (y i) :=
      padicValParity_pi3CandidateMul_prime hn3 i 0 0 y
    have hquad_cx : padicQuadBit p (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 x)) =
        Multiplicative.ofAdd (∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * x j) :=
      padicQuadBit_pi3CandidateMul_zero_zero hn i x
    have hquad_cy : padicQuadBit p (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 y)) =
        Multiplicative.ofAdd (∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * y j) :=
      padicQuadBit_pi3CandidateMul_zero_zero hn i y
    have hval_all1 : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 (fun _ ↦ 1))) = Multiplicative.ofAdd (1 : ZMod 2) :=
      padicValParity_pi3CandidateMul_prime hn3 i 0 0 (fun _ ↦ 1)
    have hquad_all1 : padicQuadBit p (fieldSquareClassMap (Rat.castHom ℚ_[p])
        (pi3CandidateMul n 0 0 (fun _ ↦ 1))) =
        Multiplicative.ofAdd (pi3Laplacian n i i) := by
      rw [padicQuadBit_pi3CandidateMul_zero_zero hn i (fun _ ↦ 1)]
      congr 1
      dsimp [pi3Laplacian]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    have hp_not_dvd3 : ¬((p : ℤ) ∣ 3) := by
      intro hdvd
      have hnat : p ∣ 3 := Int.natCast_dvd_natCast.mp hdvd
      exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hnat).resolve_left (pi3Prime_prime n i).ne_one)
    have hval_3 : padicValParity (fieldSquareClassOf (3 : ℚ_[p])
        (three_ne_zero_of_six_mul_ne_zero hm6)) = 1 := by
      simpa using padicValParity_intCast_of_not_dvd (p := p) (k := 3) hp_not_dvd3
    have hquad_3 : padicQuadBit p (fieldSquareClassOf (3 : ℚ_[p])
        (three_ne_zero_of_six_mul_ne_zero hm6)) =
        Multiplicative.ofAdd (pi3ThreeVec n i) := by
      have hc3 : fieldSquareClassOf (3 : ℚ_[p]) (three_ne_zero_of_six_mul_ne_zero hm6) =
          fieldSquareClassOf ((3 : ℤ) : ℚ_[p]) (by norm_num) := by
        unfold fieldSquareClassOf; congr 1
      rw [hc3, padicQuadBit_intCast_of_not_dvd hp_not_dvd3]
      dsimp [pi3ThreeVec, p]
      by_cases hj : jacobiSym 3 (pi3Prime n i) = 1 <;> simp [hj]
    have hm_cls : fieldSquareClassOf (m : ℚ_[p]) (cast_ne_zero_of_six_mul_ne_zero hm6) =
        fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1)) :=
      hm_padic_class i m (Or.inl rfl) _
    have hnegm_cls : fieldSquareClassOf (-(m : ℚ_[p]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1)) := by
      have hc_neg : fieldSquareClassOf (-(m : ℚ_[p]))
          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
          fieldSquareClassOf ((-m : ℤ) : ℚ_[p])
            (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
        unfold fieldSquareClassOf; congr 1
      rw [hc_neg]
      exact hm_padic_class i (-m) (Or.inr rfl) _
    have hpair_eq_iff : ∀ u₁ u₂ v₁ v₂ : FieldSquareClass ℚ_[p],
        (Additive.ofMul (u₁, u₂) = Additive.ofMul (v₁, v₂)) ↔
          (padicValParity u₁ = padicValParity v₁ ∧ padicQuadBit p u₁ = padicQuadBit p v₁ ∧
           padicValParity u₂ = padicValParity v₂ ∧ padicQuadBit p u₂ = padicQuadBit p v₂) := by
      intro u₁ u₂ v₁ v₂
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Additive.ofMul.injective h)
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨hv1, hq1, hv2, hq2⟩
        congr 1; ext
        · exact fieldSquareClass_padic_odd_ext hp2 hv1 (zmodQuadBit_injective p hq1)
        · exact fieldSquareClass_padic_odd_ext hp2 hv2 (zmodQuadBit_injective p hq2)
    have hT0 : (0 : Additive (FieldSquareClass ℚ_[p] × FieldSquareClass ℚ_[p])) =
        Additive.ofMul (1, 1) := rfl
    have hT1 : pi3KummerHom hm6 (pi3OriginTorsion hm6) =
        Additive.ofMul
          (fieldSquareClassOf (3 : ℚ_[p]) (three_ne_zero_of_six_mul_ne_zero hm6) *
             fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1)),
           fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1))) := by
      apply Additive.toMul.injective; ext
      · rw [pi3KummerHom_fst, pi3KummerFirst_originTorsion,
          fieldSquareClassOf_mul (three_ne_zero_of_six_mul_ne_zero hm6)
            (cast_ne_zero_of_six_mul_ne_zero hm6), hm_cls]
        rfl
      · rw [pi3KummerHom_snd, pi3KummerSecond_originTorsion hm6, hnegm_cls]; rfl
    have hT2 : pi3KummerHom hm6 (pi3NegThreeTorsion hm6) =
        Additive.ofMul
          (fieldSquareClassOf (3 : ℚ_[p]) (three_ne_zero_of_six_mul_ne_zero hm6),
           fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1))) := by
      apply Additive.toMul.injective; ext
      · rw [pi3KummerHom_fst, pi3KummerFirst_negThreeTorsion]; rfl
      · rw [pi3KummerHom_snd, pi3KummerSecond_negThreeTorsion hm6, hnegm_cls]; rfl
    have hT3 : pi3KummerHom hm6 (pi3PosOneTorsion hm6) =
        Additive.ofMul
          (fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 (fun _ ↦ 1)), 1) := by
      apply Additive.toMul.injective; ext
      · rw [pi3KummerHom_fst, pi3KummerFirst_posOneTorsion, hm_cls]; rfl
      · rw [pi3KummerHom_snd, pi3KummerSecond_posOneTorsion hm6]; rfl
    have hc_loc : pi3LocalMap (Rat.castHom ℚ_[p]) c =
        Additive.ofMul
          (fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 x),
           fieldSquareClassMap (Rat.castHom ℚ_[p]) (pi3CandidateMul n 0 0 y)) := rfl
    rw [hc_loc, hT0, hT1, hT2, hT3, hpair_eq_iff, hpair_eq_iff, hpair_eq_iff, hpair_eq_iff]
    simp only [map_one, map_mul, hval_cx, hval_cy, hquad_cx, hquad_cy,
      hval_all1, hquad_all1, hval_3, hquad_3, one_mul, ← ofAdd_add]
    have hmul_x : (pi3Laplacian n).mulVec x i =
        pi3Laplacian n i i * x i + ∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * x j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ pi3Laplacian n i j * x j) (Finset.mem_univ i)).symm
    have hmul_y : (pi3Laplacian n).mulVec y i =
        pi3Laplacian n i i * y i + ∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * y j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ pi3Laplacian n i j * y j) (Finset.mem_univ i)).symm
    rw [hmul_x, hmul_y]
    have hof0 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (0 : ZMod 2) := rfl
    rw [hof0]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact ramified_linear_equiv_zmod2 (x i) (y i) (pi3Laplacian n i i)
      (∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * x j)
      (∑ j ∈ Finset.univ.erase i, pi3Laplacian n i j * y j)
      (pi3ThreeVec n i)
  rw [mem_selmer2_iff]
  constructor
  · intro hsel
    refine ⟨?_, ?_⟩
    · ext i
      let _ : Fact (pi3Prime n i).Prime := ⟨pi3Prime_prime n i⟩
      exact (hram_iff i).mp (hsel.2 (pi3Prime n i)) |>.1
    · ext i
      let _ : Fact (pi3Prime n i).Prime := ⟨pi3Prime_prime n i⟩
      exact (hram_iff i).mp (hsel.2 (pi3Prime n i)) |>.2
  · rintro ⟨hlx, hly⟩
    refine ⟨?_, fun ℓ _ ↦ ?_⟩
    · rcases hm_cases with rfl | rfl
      · rw [mem_range_pi3KummerHom_real_pos (Int.natCast_pos.mpr (hn.pos hh))]
        change fieldSquareClassMap (Rat.castHom ℝ) (pi3CandidateMul n 0 0 x) = 1
        exact (fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff n 0 0 x).mpr rfl
      · rw [mem_range_pi3KummerHom_real_neg (neg_lt_zero.mpr (Int.natCast_pos.mpr (hn.pos hh)))]
        change fieldSquareClassMap (Rat.castHom ℝ) (pi3CandidateMul n 0 0 y) = 1
        exact (fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff n 0 0 y).mpr rfl
    · have hℓ_prime : ℓ.Prime := Fact.out
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        rcases hm_cases with rfl | rfl
        · rw [mem_range_pi3KummerHom_padic_two_pos hm (hn.intCast_zmod8_pos hh)]
          refine ⟨padicValParity_pi3CandidateMul_outside (by decide)
            (fun h2 ↦ hn.prime_ne_two h2 rfl) 0 0 x,
            padicValParity_pi3CandidateMul_outside (by decide)
            (fun h2 ↦ hn.prime_ne_two h2 rfl) 0 0 y, ?_⟩
          change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
            (pi3CandidateMul n 0 0 x)) =
            padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
            (pi3CandidateMul n 0 0 y))
          rw [padicTwoUnitMod4_pi3CandidateMul hn, padicTwoUnitMod4_pi3CandidateMul hn]
        · rw [mem_range_pi3KummerHom_padic_two_neg hm (hn.intCast_zmod8_neg hh)]
          refine ⟨padicValParity_pi3CandidateMul_outside (by decide)
            (fun h2 ↦ hn.prime_ne_two h2 rfl) 0 0 x,
            padicValParity_pi3CandidateMul_outside (by decide)
            (fun h2 ↦ hn.prime_ne_two h2 rfl) 0 0 y, ?_⟩
          change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
            (pi3CandidateMul n 0 0 y)) = 1
          rw [padicTwoUnitMod4_pi3CandidateMul hn]; rfl
      · by_cases hℓ3 : ℓ = 3
        · subst hℓ3
          rw [mem_range_pi3KummerHom_padic_three hm hm3]
          have hv1 : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
              (pi3CandidateMul n 0 0 x)) = 1 := by
            rw [padicValParity_pi3CandidateMul_three hn3]; rfl
          have hv2 : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
              (pi3CandidateMul n 0 0 y)) = 1 := by
            rw [padicValParity_pi3CandidateMul_three hn3]; rfl
          refine ⟨hv2, ?_⟩
          change padicUnitClassHom (fieldSquareClassMap (Rat.castHom ℚ_[3])
            (pi3CandidateMul n 0 0 y)) =
            if padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
              (pi3CandidateMul n 0 0 x)) = 1 then 1 else _
          simp only [hv1, ↓reduceIte]
          apply zmodQuadBit_injective 3
          rw [map_one]
          change padicQuadBit 3 (fieldSquareClassMap (Rat.castHom ℚ_[3])
            (pi3CandidateMul n 0 0 y)) = 1
          rw [padicQuadBit_three_pi3CandidateMul_zero_zero hn y]
          have hsum_zero : ∑ i : Fin n.primeFactors.card, pi3ThreeVec n i * y i = 0 := by
            have htot : ∑ i : Fin n.primeFactors.card,
                ((pi3Laplacian n).mulVec x i + pi3ThreeVec n i * y i) = 0 := by
              have h0 := congrArg (fun f : Fin n.primeFactors.card → ZMod 2 ↦
                ∑ i : Fin n.primeFactors.card, f i) hlx
              simpa using h0
            rw [Finset.sum_add_distrib, sum_pi3Laplacian_mulVec_eq_zero hn x, zero_add] at htot
            exact htot
          rw [hsum_zero]; rfl
        · by_cases hℓn : ℓ ∈ n.primeFactors
          · rename_i hfact
            let idx : Fin n.primeFactors.card := (pi3IdxEquiv n).symm ⟨ℓ, hℓn⟩
            have hidx_eq : pi3Prime n idx = ℓ := by
              dsimp [pi3Prime, idx]; rw [Equiv.apply_symm_apply]
            have hrow_x : (pi3Laplacian n).mulVec x idx + pi3ThreeVec n idx * y idx = 0 :=
              congrFun hlx idx
            have hrow_y : (pi3Laplacian n).mulVec y idx = 0 :=
              congrFun hly idx
            have hgoal : ∀ (q : ℕ) (_ : Fact q.Prime), pi3Prime n idx = q →
                pi3LocalMap (Rat.castHom ℚ_[q]) c ∈
                  (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[q]) hm)).range := by
              rintro _ hq rfl
              exact (hram_iff idx).mpr ⟨hrow_x, hrow_y⟩
            exact hgoal ℓ hfact hidx_eq
          · have hℓ_unram : ¬((ℓ : ℤ) ∣ 6 * m) := by
              intro hdvd
              rcases Int.Prime.dvd_mul' hℓ_prime hdvd with h6 | hdm
              · have hnat6 : ℓ ∣ 6 := Int.natCast_dvd_natCast.mp h6
                have hle6 : ℓ ≤ 6 := Nat.le_of_dvd (by decide) hnat6
                have hge2 : 2 ≤ ℓ := hℓ_prime.two_le
                interval_cases ℓ
                · exact hℓ2 rfl
                · exact hℓ3 rfl
                · norm_num at hnat6
                · norm_num at hnat6
                · exact (by decide : ¬Nat.Prime 6) hℓ_prime
              · have hnat_n : ℓ ∣ n := by
                  rcases hm_cases with rfl | rfl
                  · exact Int.natCast_dvd_natCast.mp hdm
                  · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hdm)
                exact hℓn (Nat.mem_primeFactors.mpr ⟨hℓ_prime, hnat_n, hn0⟩)
            rw [mem_range_pi3KummerHom_padic_unramified hm hℓ_unram]
            exact ⟨padicValParity_pi3CandidateMul_outside hℓ3 hℓn 0 0 x,
              padicValParity_pi3CandidateMul_outside hℓ3 hℓn 0 0 y⟩

/-- The `([-1], [1])` rational class belongs to `Selmer2 (m := -(n : ℤ))` for every
`n ∈ S(∞, h)` (`h ∈ {5, 13}`). -/
theorem negOneFirst_mem_selmer2_neg {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    (Additive.ofMul (fieldSquareClassOf (-1 : ℚ) (by norm_num), 1) :
      Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) ∈
      Selmer2 (m := -(n : ℤ)) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (hn.ne_zero hh))) := by
  have hn0 : n ≠ 0 := hn.ne_zero hh
  have hn3 : ¬(3 ∣ n) := hn.not_dvd_three hh
  have hm : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn0)
  have hm3 : ¬((3 : ℤ) ∣ -(n : ℤ)) :=
    fun hdvd ↦ hn3 (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd))
  rw [mem_selmer2_iff]
  refine ⟨?_, fun ℓ _ ↦ ?_⟩
  · rw [mem_range_pi3KummerHom_real_neg (neg_lt_zero.mpr (Int.natCast_pos.mpr (hn.pos hh)))]
    change fieldSquareClassMap (Rat.castHom ℝ) 1 = 1
    exact map_one _
  · have hℓ_prime : ℓ.Prime := Fact.out
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      rw [mem_range_pi3KummerHom_padic_two_neg hm (hn.intCast_zmod8_neg hh)]
      refine ⟨padicValParity_ratCast_neg_one 2,
        by change padicValParity (fieldSquareClassMap _ 1) = 1; simp, ?_⟩
      change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2]) 1) = 1
      rw [map_one, padicTwoUnitMod4_one]
    · by_cases hℓ3 : ℓ = 3
      · subst hℓ3
        rw [mem_range_pi3KummerHom_padic_three hm hm3]
        have hv1 : padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
            (fieldSquareClassOf (-1 : ℚ) (by norm_num))) = 1 :=
          padicValParity_ratCast_neg_one 3
        refine ⟨by change padicValParity (fieldSquareClassMap _ 1) = 1; simp, ?_⟩
        change padicUnitClassHom (fieldSquareClassMap (Rat.castHom ℚ_[3]) 1) =
          if padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
            (fieldSquareClassOf (-1 : ℚ) (by norm_num))) = 1 then 1 else _
        simp only [hv1, ↓reduceIte, map_one]
      · by_cases hℓn : ℓ ∈ n.primeFactors
        · have hp4 : ℓ % 4 = 1 := hn.prime_mod_four hℓn
          have h0 : pi3LocalMap (Rat.castHom ℚ_[ℓ])
              (Additive.ofMul (fieldSquareClassOf (-1 : ℚ) (by norm_num),
                (1 : FieldSquareClass ℚ))) = 0 := by
            apply Additive.toMul.injective; ext
            · change fieldSquareClassMap (Rat.castHom ℚ_[ℓ])
                (fieldSquareClassOf (-1 : ℚ) (by norm_num)) = 1
              rw [fieldSquareClassMap_of_eq (Rat.castHom ℚ_[ℓ])
                (a := (-1 : ℚ)) (b := (-1 : ℚ_[ℓ])) (by norm_num) (by norm_num) (by simp),
                fieldSquareClass_padic_odd_neg_one_of_mod_four hp4]
            · change fieldSquareClassMap (Rat.castHom ℚ_[ℓ]) 1 = 1
              exact map_one _
          rw [h0]; exact zero_mem _
        · have hℓ_unram : ¬((ℓ : ℤ) ∣ 6 * -(n : ℤ)) := by
            intro hdvd
            rcases Int.Prime.dvd_mul' hℓ_prime hdvd with h6 | hdm
            · have hnat6 : ℓ ∣ 6 := Int.natCast_dvd_natCast.mp h6
              have hle6 : ℓ ≤ 6 := Nat.le_of_dvd (by decide) hnat6
              have hge2 : 2 ≤ ℓ := hℓ_prime.two_le
              interval_cases ℓ
              · exact hℓ2 rfl
              · exact hℓ3 rfl
              · norm_num at hnat6
              · norm_num at hnat6
              · exact (by decide : ¬Nat.Prime 6) hℓ_prime
            · exact hℓn (Nat.mem_primeFactors.mpr
                ⟨hℓ_prime, Int.natCast_dvd_natCast.mp (dvd_neg.mp hdm), hn0⟩)
          rw [mem_range_pi3KummerHom_padic_unramified hm hℓ_unram]
          exact ⟨padicValParity_ratCast_neg_one ℓ,
            by change padicValParity (fieldSquareClassMap _ 1) = 1; simp⟩

private theorem selmer2_components_mem_pi3CandidateHom {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) {m : ℤ} (hm_cases : m = (n : ℤ) ∨ m = -(n : ℤ))
    (hm : m ≠ 0) {c : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)}
    (hc : c ∈ Selmer2 hm) :
    Additive.ofMul (Additive.toMul c).1 ∈ (pi3CandidateHom n).range ∧
    Additive.ofMul (Additive.toMul c).2 ∈ (pi3CandidateHom n).range := by
  rw [mem_selmer2_iff] at hc
  have hn3 : ¬(3 ∣ n) := hn.not_dvd_three hh
  have hn0 : n ≠ 0 := hn.ne_zero hh
  have hboth : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → ℓ ∉ n.primeFactors →
      padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ]) (Additive.toMul c).1) = 1 ∧
      padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[ℓ]) (Additive.toMul c).2) = 1 := by
    intro ℓ _ hℓ3 hℓn
    have hℓ_prime : ℓ.Prime := Fact.out
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have hloc := hc.2 2
      rcases hm_cases with rfl | rfl
      · obtain ⟨hv1, hv2, -⟩ :=
          (mem_range_pi3KummerHom_padic_two_pos hm (hn.intCast_zmod8_pos hh) _).mp hloc
        exact ⟨hv1, hv2⟩
      · obtain ⟨hv1, hv2, -⟩ :=
          (mem_range_pi3KummerHom_padic_two_neg hm (hn.intCast_zmod8_neg hh) _).mp hloc
        exact ⟨hv1, hv2⟩
    · have hℓ_unram : ¬((ℓ : ℤ) ∣ 6 * m) := by
        intro hdvd
        rcases Int.Prime.dvd_mul' hℓ_prime hdvd with h6 | hdm
        · have hnat6 : ℓ ∣ 6 := Int.natCast_dvd_natCast.mp h6
          have hle6 : ℓ ≤ 6 := Nat.le_of_dvd (by decide) hnat6
          have hge2 : 2 ≤ ℓ := hℓ_prime.two_le
          interval_cases ℓ
          · exact hℓ2 rfl
          · exact hℓ3 rfl
          · norm_num at hnat6
          · norm_num at hnat6
          · exact (by decide : ¬Nat.Prime 6) hℓ_prime
        · have hnat_n : ℓ ∣ n := by
            rcases hm_cases with rfl | rfl
            · exact Int.natCast_dvd_natCast.mp hdm
            · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hdm)
          exact hℓn (Nat.mem_primeFactors.mpr ⟨hℓ_prime, hnat_n, hn0⟩)
      exact (mem_range_pi3KummerHom_padic_unramified hm hℓ_unram _).mp (hc.2 ℓ)
  rw [mem_range_pi3CandidateHom_iff, mem_range_pi3CandidateHom_iff]
  exact ⟨fun ℓ _ hℓ3 hℓn ↦ (hboth ℓ hℓ3 hℓn).1, fun ℓ _ hℓ3 hℓn ↦ (hboth ℓ hℓ3 hℓn).2⟩

/-- Explicit additive group equivalence
`ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n) ≃+ Selmer2 (m := +(n : ℤ))`
for every `n ∈ S(∞, h)` (`h ∈ {5, 13}`). -/
noncomputable def selmer2PosAddEquiv {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    (ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) ≃+
      Selmer2 (m := (n : ℤ)) (Int.natCast_ne_zero.mpr (hn.ne_zero hh)) := by
  let hm : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hn.ne_zero hh)
  let hm6 := six_mul_cast_ne_zero (K := ℚ) hm
  let gPos : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
    pi3KummerHom hm6 (pi3NegThreeTorsion hm6)
  have hgPos_mem : gPos ∈ Selmer2 hm := pi3KummerHom_mem_selmer2 hm _
  have hgPos_eq : gPos =
      Additive.ofMul (pi3CandidateMul n 0 1 0, pi3CandidateMul n 1 0 (fun _ ↦ 1)) := by
    apply Additive.toMul.injective; ext
    · rw [pi3KummerHom_fst, pi3KummerFirst_negThreeTorsion]
      change fieldSquareClassOf (3 : ℚ) _ = pi3CandidateMul n 0 1 0
      unfold pi3CandidateMul
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp only [Pi.zero_apply, h0, h1, pow_zero, pow_one, one_mul, Finset.prod_const_one, mul_one]
      unfold fieldSquareClassOf; congr 1
    · rw [pi3KummerHom_snd, pi3KummerSecond_negThreeTorsion hm6]
      have hcongr : fieldSquareClassOf (-((n : ℤ) : ℚ))
          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
          fieldSquareClassOf (-1 : ℚ) (by norm_num) *
            fieldSquareClassOf (n : ℚ) (Nat.cast_ne_zero.mpr (hn.ne_zero hh)) := by
        rw [← fieldSquareClassOf_mul]
        unfold fieldSquareClassOf; congr 1; apply Units.ext; simp
      rw [hcongr, fieldSquareClassOf_nat_eq_pi3CandidateMul_all_one (hn.ne_zero hh) hn.1]
      change fieldSquareClassOf (-1 : ℚ) _ * pi3CandidateMul n 0 0 (fun _ ↦ 1) =
        pi3CandidateMul n 1 0 (fun _ ↦ 1)
      have h100 : pi3CandidateMul n 1 0 0 = fieldSquareClassOf (-1 : ℚ) (by norm_num) := by
        unfold pi3CandidateMul
        have h0 : (0 : ZMod 2).val = 0 := rfl
        have h1 : (1 : ZMod 2).val = 1 := rfl
        simp [h0, h1]
      rw [← h100, pi3CandidateMul_mul]
      congr 1
  let fwdHom : (ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) →+
      Selmer2 hm :=
    { toFun := fun ⟨α, ⟨⟨x, y⟩, hxy⟩⟩ ↦
        ⟨Additive.ofMul
            (pi3CandidateMul n 0 α x,
             pi3CandidateMul n α 0 (α • (fun _ ↦ (1 : ZMod 2)) + y)), by
          have hsplit : (Additive.ofMul
              (pi3CandidateMul n 0 α x,
               pi3CandidateMul n α 0 (α • (fun _ ↦ (1 : ZMod 2)) + y)) :
              Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) =
              α.val • gPos + Additive.ofMul (pi3CandidateMul n 0 0 x, pi3CandidateMul n 0 0 y) := by
            rw [hgPos_eq]
            rcases zmod2_cases α with rfl | rfl
            · change _ = 0 • _ + _
              rw [zero_nsmul, zero_add, zero_smul, zero_add]
            · change _ = 1 • _ + _
              rw [one_nsmul, one_smul]
              apply Additive.toMul.injective; ext
              · change Additive.toMul (pi3CandidateHom n (0, 1, x)) =
                  Additive.toMul (pi3CandidateHom n (0, 1, 0) + pi3CandidateHom n (0, 0, x))
                rw [← map_add]; simp
              · change Additive.toMul (pi3CandidateHom n (1, 0, (fun _ ↦ 1) + y)) =
                  Additive.toMul (pi3CandidateHom n (1, 0, fun _ ↦ 1) + pi3CandidateHom n (0, 0, y))
                rw [← map_add]; simp
          rw [hsplit]
          exact add_mem (nsmul_mem hgPos_mem α.val)
            ((pi3Candidate_zero_mem_selmer2_iff hh hn (Or.inl rfl) hm x y).mpr hxy)⟩
      map_zero' := by
        apply Subtype.ext
        change Additive.ofMul (pi3CandidateMul n 0 0 0, pi3CandidateMul n 0 0 (0 • _ + 0)) = 0
        rw [zero_smul, zero_add]
        exact Prod.ext (by change pi3CandidateHom n 0 = 0; exact map_zero _)
          (by change pi3CandidateHom n 0 = 0; exact map_zero _)
      map_add' := fun ⟨α₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨α₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ ↦ by
        apply Subtype.ext
        apply Additive.toMul.injective; ext
        · change Additive.toMul (pi3CandidateHom n (0, α₁ + α₂, x₁ + x₂)) =
            Additive.toMul (pi3CandidateHom n (0, α₁, x₁) + pi3CandidateHom n (0, α₂, x₂))
          rw [← map_add]; simp
        · change Additive.toMul
            (pi3CandidateHom n (α₁ + α₂, 0, (α₁ + α₂) • (fun _ ↦ 1) + (y₁ + y₂))) =
            Additive.toMul (pi3CandidateHom n (α₁, 0, α₁ • (fun _ ↦ 1) + y₁) +
              pi3CandidateHom n (α₂, 0, α₂ • (fun _ ↦ 1) + y₂))
          rw [← map_add]
          congr 2
          ext i <;> simp [add_smul, add_assoc, add_left_comm, add_comm] }
  refine AddEquiv.ofBijective fwdHom ⟨?_, ?_⟩
  · rintro ⟨α₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨α₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ heq
    have hval_eq : (fwdHom (α₁, ⟨(x₁, y₁), h₁⟩)).1 = (fwdHom (α₂, ⟨(x₂, y₂), h₂⟩)).1 :=
      congrArg Subtype.val heq
    dsimp [fwdHom] at hval_eq
    have hpair := Prod.mk.inj (Additive.ofMul.injective hval_eq)
    obtain ⟨-, hα, hx⟩ := pi3CandidateMul_injective (hn.not_dvd_three hh) hpair.1
    obtain ⟨-, -, hy_add⟩ := pi3CandidateMul_injective (hn.not_dvd_three hh) hpair.2
    subst hα; subst hx
    have hy : y₁ = y₂ := add_left_cancel hy_add
    subst hy; rfl
  · rintro ⟨c, hc⟩
    obtain ⟨⟨⟨ε₁, α₁, x⟩, hx_eq⟩, ⟨⟨ε₂, α₂, y⟩, hy_eq⟩⟩ :=
      selmer2_components_mem_pi3CandidateHom hh hn (Or.inl rfl) hm hc
    let c' : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) := α₁.val • gPos + c
    have hc'_mem : c' ∈ Selmer2 hm := add_mem (nsmul_mem hgPos_mem α₁.val) hc
    let y' := α₁ • (fun _ : Fin n.primeFactors.card ↦ (1 : ZMod 2)) + y
    let ε₂' := α₁ + ε₂
    have hc'_eq : c' = Additive.ofMul
        (pi3CandidateMul n ε₁ 0 x, pi3CandidateMul n ε₂' α₂ y') := by
      have hc_orig : c = Additive.ofMul
          (pi3CandidateMul n ε₁ α₁ x, pi3CandidateMul n ε₂ α₂ y) := by
        apply Additive.toMul.injective; ext
        · exact (Additive.ofMul.injective hx_eq).symm
        · exact (Additive.ofMul.injective hy_eq).symm
      dsimp [c', y', ε₂']
      rw [hc_orig, hgPos_eq]
      rcases zmod2_cases α₁ with rfl | rfl
      · change 0 • _ + _ = _
        rw [zero_nsmul, zero_add, zero_smul, zero_add, zero_add]
      · change 1 • _ + _ = _
        rw [one_nsmul, one_smul]
        apply Additive.toMul.injective; ext
        · change Additive.toMul (pi3CandidateHom n (0, 1, 0) + pi3CandidateHom n (ε₁, 1, x)) =
            Additive.toMul (pi3CandidateHom n (ε₁, 0, x))
          rw [← map_add]; congr 2; ext <;> simp [zmod2_add_self]
        · change Additive.toMul
            (pi3CandidateHom n (1, 0, fun _ ↦ 1) + pi3CandidateHom n (ε₂, α₂, y)) =
            Additive.toMul (pi3CandidateHom n (1 + ε₂, α₂, (fun _ ↦ 1) + y))
          rw [← map_add]; congr 2; simp
    have hc'_sel := (mem_selmer2_iff hm c').mp hc'_mem
    have hε₁ : ε₁ = 0 := by
      have hreal := (mem_range_pi3KummerHom_real_pos (Int.natCast_pos.mpr (hn.pos hh)) _).mp hc'_sel.1
      rw [hc'_eq] at hreal
      exact (fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff n ε₁ 0 x).mp hreal
    have hα₂ : α₂ = 0 := by
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hm3 : ¬((3 : ℤ) ∣ (n : ℤ)) :=
        fun hdvd ↦ hn.not_dvd_three hh (Int.natCast_dvd_natCast.mp hdvd)
      have hv2 := (mem_range_pi3KummerHom_padic_three hm hm3 _).mp (hc'_sel.2 3) |>.1
      rw [hc'_eq] at hv2
      change padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
        (pi3CandidateMul n ε₂' α₂ y')) = 1 at hv2
      rw [padicValParity_pi3CandidateMul_three (hn.not_dvd_three hh)] at hv2
      exact Additive.ofMul.injective hv2
    have hε₂' : ε₂' = 0 := by
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hmod4 := (mem_range_pi3KummerHom_padic_two_pos hm (hn.intCast_zmod8_pos hh) _).mp
        (hc'_sel.2 2) |>.2.2
      rw [hc'_eq, hε₁, hα₂] at hmod4
      change padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
        (pi3CandidateMul n 0 0 x)) =
        padicTwoUnitMod4 (fieldSquareClassMap (Rat.castHom ℚ_[2])
        (pi3CandidateMul n ε₂' 0 y')) at hmod4
      rw [padicTwoUnitMod4_pi3CandidateMul hn, padicTwoUnitMod4_pi3CandidateMul hn] at hmod4
      rcases zmod2_cases ε₂' with h0 | h1
      · exact h0
      · rw [h1] at hmod4
        exact absurd hmod4 (by decide)
    rw [hc'_eq, hε₁, hα₂, hε₂'] at hc'_mem
    have hxy'_mem : (x, y') ∈ selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n) :=
      (pi3Candidate_zero_mem_selmer2_iff hh hn (Or.inl rfl) hm x y').mp hc'_mem
    refine ⟨(α₁, ⟨(x, y'), hxy'_mem⟩), ?_⟩
    apply Subtype.ext
    change Additive.ofMul
        (pi3CandidateMul n 0 α₁ x, pi3CandidateMul n α₁ 0 (α₁ • (fun _ ↦ 1) + y')) = c
    have hy_back : α₁ • (fun _ : Fin n.primeFactors.card ↦ (1 : ZMod 2)) + y' = y := by
      dsimp [y']
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_assoc, zmod2_add_self, zero_add]
    have hε₂_back : α₁ = ε₂ := by
      have : α₁ + ε₂ = 0 := hε₂'
      calc
        α₁ = α₁ + (α₁ + ε₂) := by rw [this, add_zero]
        _ = (α₁ + α₁) + ε₂ := (add_assoc _ _ _).symm
        _ = ε₂ := by rw [zmod2_add_self, zero_add]
    rw [hy_back]
    subst hε₂_back
    apply Additive.toMul.injective; ext
    · subst hε₁; exact Additive.ofMul.injective hx_eq
    · subst hα₂; exact Additive.ofMul.injective hy_eq

/-- Explicit additive group equivalence
`ZMod 2 × ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n) ≃+ Selmer2 (m := -(n : ℤ))`
for every `n ∈ S(∞, h)` (`h ∈ {5, 13}`). -/
noncomputable def selmer2NegAddEquiv {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    (ZMod 2 × ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) ≃+
      Selmer2 (m := -(n : ℤ))
        (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (hn.ne_zero hh))) := by
  let hm : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (hn.ne_zero hh))
  let hm6 := six_mul_cast_ne_zero (K := ℚ) hm
  let gNeg : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
    pi3KummerHom hm6 (pi3NegThreeTorsion hm6)
  let cNeg1 : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
    Additive.ofMul (fieldSquareClassOf (-1 : ℚ) (by norm_num), 1)
  have hgNeg_mem : gNeg ∈ Selmer2 hm := pi3KummerHom_mem_selmer2 hm _
  have hcNeg1_mem : cNeg1 ∈ Selmer2 hm := negOneFirst_mem_selmer2_neg hh hn
  have hgNeg_eq : gNeg =
      Additive.ofMul (pi3CandidateMul n 0 1 0, pi3CandidateMul n 0 0 (fun _ ↦ 1)) := by
    apply Additive.toMul.injective; ext
    · rw [pi3KummerHom_fst, pi3KummerFirst_negThreeTorsion]
      change fieldSquareClassOf (3 : ℚ) _ = pi3CandidateMul n 0 1 0
      unfold pi3CandidateMul
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp only [Pi.zero_apply, h0, h1, pow_zero, pow_one, one_mul, Finset.prod_const_one, mul_one]
      unfold fieldSquareClassOf; congr 1
    · rw [pi3KummerHom_snd, pi3KummerSecond_negThreeTorsion hm6]
      have hcongr : fieldSquareClassOf (-((-(n : ℤ) : ℤ) : ℚ))
          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
          fieldSquareClassOf (n : ℚ) (Nat.cast_ne_zero.mpr (hn.ne_zero hh)) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; simp
      rw [hcongr, fieldSquareClassOf_nat_eq_pi3CandidateMul_all_one (hn.ne_zero hh) hn.1]
      rfl
  have hcNeg1_eq : cNeg1 =
      Additive.ofMul (pi3CandidateMul n 1 0 0, pi3CandidateMul n 0 0 0) := by
    apply Additive.toMul.injective; ext
    · change fieldSquareClassOf (-1 : ℚ) _ = pi3CandidateMul n 1 0 0
      unfold pi3CandidateMul
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp [h0, h1]
    · change (1 : FieldSquareClass ℚ) = pi3CandidateMul n 0 0 0
      unfold pi3CandidateMul
      have h0 : (0 : ZMod 2).val = 0 := rfl
      simp [h0]
  let fwdHom : (ZMod 2 × ZMod 2 × selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) →+
      Selmer2 hm :=
    { toFun := fun ⟨ε, α, ⟨⟨x, y⟩, hxy⟩⟩ ↦
        ⟨Additive.ofMul
            (pi3CandidateMul n ε α x,
             pi3CandidateMul n 0 0 (α • (fun _ ↦ (1 : ZMod 2)) + y)), by
          have hsplit : (Additive.ofMul
              (pi3CandidateMul n ε α x,
               pi3CandidateMul n 0 0 (α • (fun _ ↦ (1 : ZMod 2)) + y)) :
              Additive (FieldSquareClass ℚ × FieldSquareClass ℚ)) =
              ε.val • cNeg1 + α.val • gNeg +
                Additive.ofMul (pi3CandidateMul n 0 0 x, pi3CandidateMul n 0 0 y) := by
            rw [hcNeg1_eq, hgNeg_eq]
            rcases zmod2_cases ε with rfl | rfl <;> rcases zmod2_cases α with rfl | rfl
            · change _ = 0 • _ + 0 • _ + _
              rw [zero_nsmul, zero_nsmul, add_zero, zero_add, zero_smul, zero_add]
            · change _ = 0 • _ + 1 • _ + _
              rw [zero_nsmul, zero_add, one_nsmul, one_smul]
              apply Additive.toMul.injective; ext
              · change Additive.toMul (pi3CandidateHom n (0, 1, x)) =
                  Additive.toMul (pi3CandidateHom n (0, 1, 0) + pi3CandidateHom n (0, 0, x))
                rw [← map_add]; simp
              · change Additive.toMul (pi3CandidateHom n (0, 0, (fun _ ↦ 1) + y)) =
                  Additive.toMul (pi3CandidateHom n (0, 0, fun _ ↦ 1) + pi3CandidateHom n (0, 0, y))
                rw [← map_add]; simp
            · change _ = 1 • _ + 0 • _ + _
              rw [one_nsmul, zero_nsmul, add_zero, zero_smul, zero_add]
              apply Additive.toMul.injective; ext
              · change Additive.toMul (pi3CandidateHom n (1, 0, x)) =
                  Additive.toMul (pi3CandidateHom n (1, 0, 0) + pi3CandidateHom n (0, 0, x))
                rw [← map_add]; simp
              · change Additive.toMul (pi3CandidateHom n (0, 0, y)) =
                  Additive.toMul (pi3CandidateHom n (0, 0, 0) + pi3CandidateHom n (0, 0, y))
                rw [← map_add]; simp
            · change _ = 1 • _ + 1 • _ + _
              rw [one_nsmul, one_nsmul, one_smul]
              apply Additive.toMul.injective; ext
              · change Additive.toMul (pi3CandidateHom n (1, 1, x)) =
                  Additive.toMul (pi3CandidateHom n (1, 0, 0) + pi3CandidateHom n (0, 1, 0) +
                    pi3CandidateHom n (0, 0, x))
                rw [← map_add, ← map_add]; simp
              · change Additive.toMul (pi3CandidateHom n (0, 0, (fun _ ↦ 1) + y)) =
                  Additive.toMul (pi3CandidateHom n (0, 0, 0) +
                    pi3CandidateHom n (0, 0, fun _ ↦ 1) + pi3CandidateHom n (0, 0, y))
                rw [← map_add, ← map_add]; simp
          rw [hsplit]
          exact add_mem (add_mem (nsmul_mem hcNeg1_mem ε.val) (nsmul_mem hgNeg_mem α.val))
            ((pi3Candidate_zero_mem_selmer2_iff hh hn (Or.inr rfl) hm x y).mpr hxy)⟩
      map_zero' := by
        apply Subtype.ext
        change Additive.ofMul (pi3CandidateMul n 0 0 0, pi3CandidateMul n 0 0 (0 • _ + 0)) = 0
        rw [zero_smul, zero_add]
        exact Prod.ext (by change pi3CandidateHom n 0 = 0; exact map_zero _)
          (by change pi3CandidateHom n 0 = 0; exact map_zero _)
      map_add' := fun ⟨ε₁, α₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨ε₂, α₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ ↦ by
        apply Subtype.ext
        apply Additive.toMul.injective; ext
        · change Additive.toMul (pi3CandidateHom n (ε₁ + ε₂, α₁ + α₂, x₁ + x₂)) =
            Additive.toMul (pi3CandidateHom n (ε₁, α₁, x₁) + pi3CandidateHom n (ε₂, α₂, x₂))
          rw [← map_add]; simp
        · change Additive.toMul
            (pi3CandidateHom n (0, 0, (α₁ + α₂) • (fun _ ↦ 1) + (y₁ + y₂))) =
            Additive.toMul (pi3CandidateHom n (0, 0, α₁ • (fun _ ↦ 1) + y₁) +
              pi3CandidateHom n (0, 0, α₂ • (fun _ ↦ 1) + y₂))
          rw [← map_add]
          congr 2
          ext i <;> simp [add_smul, add_assoc, add_left_comm, add_comm] }
  refine AddEquiv.ofBijective fwdHom ⟨?_, ?_⟩
  · rintro ⟨ε₁, α₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨ε₂, α₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ heq
    have hval_eq : (fwdHom (ε₁, α₁, ⟨(x₁, y₁), h₁⟩)).1 = (fwdHom (ε₂, α₂, ⟨(x₂, y₂), h₂⟩)).1 :=
      congrArg Subtype.val heq
    dsimp [fwdHom] at hval_eq
    have hpair := Prod.mk.inj (Additive.ofMul.injective hval_eq)
    obtain ⟨hε, hα, hx⟩ := pi3CandidateMul_injective (hn.not_dvd_three hh) hpair.1
    obtain ⟨-, -, hy_add⟩ := pi3CandidateMul_injective (hn.not_dvd_three hh) hpair.2
    subst hε; subst hα; subst hx
    have hy : y₁ = y₂ := add_left_cancel hy_add
    subst hy; rfl
  · rintro ⟨c, hc⟩
    obtain ⟨⟨⟨ε₁, α₁, x⟩, hx_eq⟩, ⟨⟨ε₂, α₂, y⟩, hy_eq⟩⟩ :=
      selmer2_components_mem_pi3CandidateHom hh hn (Or.inr rfl) hm hc
    let c' : Additive (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
      ε₁.val • cNeg1 + α₁.val • gNeg + c
    have hc'_mem : c' ∈ Selmer2 hm :=
      add_mem (add_mem (nsmul_mem hcNeg1_mem ε₁.val) (nsmul_mem hgNeg_mem α₁.val)) hc
    let y' := α₁ • (fun _ : Fin n.primeFactors.card ↦ (1 : ZMod 2)) + y
    have hc'_eq : c' = Additive.ofMul
        (pi3CandidateMul n 0 0 x, pi3CandidateMul n ε₂ α₂ y') := by
      have hc_orig : c = Additive.ofMul
          (pi3CandidateMul n ε₁ α₁ x, pi3CandidateMul n ε₂ α₂ y) := by
        apply Additive.toMul.injective; ext
        · exact (Additive.ofMul.injective hx_eq).symm
        · exact (Additive.ofMul.injective hy_eq).symm
      dsimp [c', y']
      rw [hc_orig, hcNeg1_eq, hgNeg_eq]
      rcases zmod2_cases ε₁ with rfl | rfl <;> rcases zmod2_cases α₁ with rfl | rfl
      · change 0 • _ + 0 • _ + _ = _
        rw [zero_nsmul, zero_nsmul, add_zero, zero_add, zero_smul, zero_add]
      · change 0 • _ + 1 • _ + _ = _
        rw [zero_nsmul, zero_add, one_nsmul, one_smul]
        apply Additive.toMul.injective; ext
        · change Additive.toMul (pi3CandidateHom n (0, 1, 0) + pi3CandidateHom n (0, 1, x)) =
            Additive.toMul (pi3CandidateHom n (0, 0, x))
          rw [← map_add]; congr 2; ext <;> simp [zmod2_add_self]
        · change Additive.toMul
            (pi3CandidateHom n (0, 0, fun _ ↦ 1) + pi3CandidateHom n (ε₂, α₂, y)) =
            Additive.toMul (pi3CandidateHom n (ε₂, α₂, (fun _ ↦ 1) + y))
          rw [← map_add]; congr 2; simp
      · change 1 • _ + 0 • _ + _ = _
        rw [one_nsmul, zero_nsmul, add_zero, zero_smul, zero_add]
        apply Additive.toMul.injective; ext
        · change Additive.toMul (pi3CandidateHom n (1, 0, 0) + pi3CandidateHom n (1, 0, x)) =
            Additive.toMul (pi3CandidateHom n (0, 0, x))
          rw [← map_add]; congr 2; ext <;> simp [zmod2_add_self]
        · change Additive.toMul (pi3CandidateHom n (0, 0, 0) + pi3CandidateHom n (ε₂, α₂, y)) =
            Additive.toMul (pi3CandidateHom n (ε₂, α₂, y))
          rw [← map_add]; congr 2; simp
      · change 1 • _ + 1 • _ + _ = _
        rw [one_nsmul, one_nsmul, one_smul]
        apply Additive.toMul.injective; ext
        · change Additive.toMul
            (pi3CandidateHom n (1, 0, 0) + pi3CandidateHom n (0, 1, 0) +
              pi3CandidateHom n (1, 1, x)) =
            Additive.toMul (pi3CandidateHom n (0, 0, x))
          rw [← map_add, ← map_add]; congr 2; ext <;> simp [zmod2_add_self]
        · change Additive.toMul
            (pi3CandidateHom n (0, 0, 0) + pi3CandidateHom n (0, 0, fun _ ↦ 1) +
              pi3CandidateHom n (ε₂, α₂, y)) =
            Additive.toMul (pi3CandidateHom n (ε₂, α₂, (fun _ ↦ 1) + y))
          rw [← map_add, ← map_add]; congr 2; simp
    have hc'_sel := (mem_selmer2_iff hm c').mp hc'_mem
    have hε₂ : ε₂ = 0 := by
      have hreal := (mem_range_pi3KummerHom_real_neg
        (neg_lt_zero.mpr (Int.natCast_pos.mpr (hn.pos hh))) _).mp hc'_sel.1
      rw [hc'_eq] at hreal
      exact (fieldSquareClassMap_real_pi3CandidateMul_eq_one_iff n ε₂ α₂ y').mp hreal
    have hα₂ : α₂ = 0 := by
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hm3 : ¬((3 : ℤ) ∣ -(n : ℤ)) :=
        fun hdvd ↦ hn.not_dvd_three hh (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd))
      have hv2 := (mem_range_pi3KummerHom_padic_three hm hm3 _).mp (hc'_sel.2 3) |>.1
      rw [hc'_eq] at hv2
      change padicValParity (fieldSquareClassMap (Rat.castHom ℚ_[3])
        (pi3CandidateMul n ε₂ α₂ y')) = 1 at hv2
      rw [padicValParity_pi3CandidateMul_three (hn.not_dvd_three hh)] at hv2
      exact Additive.ofMul.injective hv2
    rw [hc'_eq, hε₂, hα₂] at hc'_mem
    have hxy'_mem : (x, y') ∈ selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n) :=
      (pi3Candidate_zero_mem_selmer2_iff hh hn (Or.inr rfl) hm x y').mp hc'_mem
    refine ⟨(ε₁, α₁, ⟨(x, y'), hxy'_mem⟩), ?_⟩
    apply Subtype.ext
    change Additive.ofMul
        (pi3CandidateMul n ε₁ α₁ x, pi3CandidateMul n 0 0 (α₁ • (fun _ ↦ 1) + y')) = c
    have hy_back : α₁ • (fun _ : Fin n.primeFactors.card ↦ (1 : ZMod 2)) + y' = y := by
      dsimp [y']
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hy_back]
    apply Additive.toMul.injective; ext
    · exact Additive.ofMul.injective hx_eq
    · subst hε₂; subst hα₂; exact Additive.ofMul.injective hy_eq

/-- Exact cardinality `# Sel^{(2)}(E_{n, π/3}/ℚ) = 2 · # selmerPlusSubmodule` for all
`n ∈ S(∞, h)` (`h ∈ {5, 13}`). -/
theorem selmerCardPi3_eq_two_mul_plus {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    selmerCardPi3 n =
      2 * Nat.card (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) := by
  have hn0 := hn.ne_zero hh
  unfold selmerCardPi3
  simp only [hn0, ↓reduceDIte]
  rw [← Nat.card_congr (selmer2PosAddEquiv hh hn).toEquiv, Nat.card_prod, Nat.card_zmod]

/-- **Exact `2`-Selmer Group Doubling Theorem (`# Sel^{(2)}(E_{n, 2π/3}) = 2 · # Sel^{(2)}(E_{n, π/3})`)**:
for every admissible `n ∈ S(∞, 5) ∪ S(∞, 13)`, the `2`-Selmer group of Bhowmick's `(2π/3)`-congruent
curve `E_{n, 2π/3}` has **exactly twice** the cardinality of the `2`-Selmer group of Bhowmick–Pal's
`(π/3)`-congruent curve `E_{n, π/3}`. -/
theorem selmerCardTwoPi3_eq_two_mul_selmerCardPi3 {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    selmerCardTwoPi3 n = 2 * selmerCardPi3 n := by
  have hn0 := hn.ne_zero hh
  rw [selmerCardPi3_eq_two_mul_plus hh hn]
  unfold selmerCardTwoPi3
  simp only [hn0, ↓reduceDIte]
  rw [← Nat.card_congr (selmer2NegAddEquiv hh hn).toEquiv,
    Nat.card_prod, Nat.card_prod, Nat.card_zmod]

theorem selmerCardPi3_eq_four_mul_two_pow {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    selmerCardPi3 n = 4 * 2 ^ selmerRankPi3 n ∧
    selmerRankPi3 n + 1 =
      Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) := by
  obtain ⟨_, hge1, hcard⟩ := selmerPlusSubmodule_finrank_parity_and_card (t := pi3ThreeVec n)
    (pi3Laplacian_isSymm hn) (pi3Laplacian_mulVec_one n)
  have hd1 : 1 ≤ Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) :=
    hge1 (hn.primeFactors_card_pos hh)
  set d := Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))
  have hsc : selmerCardPi3 n = 2 ^ (d + 1) := by
    rw [selmerCardPi3_eq_two_mul_plus hh hn, hcard, ← pow_succ']
  have hrnk : selmerRankPi3 n = d - 1 := by
    unfold selmerRankPi3
    rw [hsc, Nat.log_pow (by decide : 1 < 2)]
    omega
  refine ⟨?_, by omega⟩
  rw [hsc, hrnk]
  have hd_eq : d + 1 = 2 + (d - 1) := by omega
  rw [hd_eq, pow_add]
  norm_num

theorem selmerCardTwoPi3_eq_four_mul_two_pow {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    selmerCardTwoPi3 n = 4 * 2 ^ selmerRankTwoPi3 n ∧
    selmerRankTwoPi3 n =
      Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) := by
  obtain ⟨_, hge1, hcard⟩ := selmerPlusSubmodule_finrank_parity_and_card (t := pi3ThreeVec n)
    (pi3Laplacian_isSymm hn) (pi3Laplacian_mulVec_one n)
  have hd1 : 1 ≤ Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) :=
    hge1 (hn.primeFactors_card_pos hh)
  set d := Module.finrank (ZMod 2) (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))
  have hsc : selmerCardTwoPi3 n = 2 ^ (d + 2) := by
    rw [selmerCardTwoPi3_eq_two_mul_selmerCardPi3 hh hn,
      selmerCardPi3_eq_two_mul_plus hh hn, hcard]
    ring
  have hrnk : selmerRankTwoPi3 n = d := by
    unfold selmerRankTwoPi3
    rw [hsc, Nat.log_pow (by decide : 1 < 2)]
    omega
  refine ⟨?_, hrnk⟩
  rw [hsc, hrnk, show d + 2 = 2 + d by omega, pow_add]
  norm_num

/-- **Exact `2`-Selmer Rank-Shift Identity (`s(E_{n, 2π/3}) = s(E_{n, π/3}) + 1`)**:
unconditionally holds for every `n ∈ S(∞, 5) ∪ S(∞, 13)`. -/
theorem selmerRankTwoPi3_eq_succ {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    selmerRankTwoPi3 n = selmerRankPi3 n + 1 := by
  rw [(selmerCardTwoPi3_eq_four_mul_two_pow hh hn).2,
    (selmerCardPi3_eq_four_mul_two_pow hh hn).2]

/-- **`2`-Selmer Parity on `S(∞, 5)` (Wei–Guo `arXiv:2210.01678`, Theorem 1.3; Bhowmick–Pal
`arXiv:2602.08912v2`, Theorem 6.1)**: every `n ∈ S(∞, 5)` has **even** `2`-Selmer rank
`s(E_{n, π/3})` (and **odd** `s(E_{n, 2π/3}) ≥ 1`). -/
theorem even_selmerRankPi3_of_admissible_five {n : ℕ} (hn : AdmissiblePi3 5 n) :
    Even (selmerRankPi3 n) := by
  obtain ⟨hpar, _, _⟩ := selmerPlusSubmodule_finrank_parity_and_card (t := pi3ThreeVec n)
    (pi3Laplacian_isSymm hn) (pi3Laplacian_mulVec_one n)
  have hsum := sum_pi3ThreeVec_eq (Or.inl rfl) hn
  simp only [↓reduceIte] at hsum
  have hnot_ev : ¬Even (Module.finrank (ZMod 2)
      (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))) := by
    rw [hpar, hsum]; exact one_ne_zero
  rw [← (selmerCardPi3_eq_four_mul_two_pow (Or.inl rfl) hn).2] at hnot_ev
  rcases Nat.even_or_odd (selmerRankPi3 n) with hev | ⟨k, hk⟩
  · exact hev
  · exfalso; apply hnot_ev
    exact ⟨k + 1, by omega⟩

/-- **`2`-Selmer Parity & Non-Vanishing on `S(∞, 13)` (Wei–Guo `arXiv:2210.01678`, Theorem 1.3;
Bhowmick–Pal `arXiv:2602.08912v2`, Theorem 6.1)**: every `n ∈ S(∞, 13)` has **odd** `2`-Selmer rank
`s(E_{n, π/3}) ≥ 1` (hence `# Sel^{(2)}(E_{n, π/3}/ℚ) ≥ 8`, and **even** `s(E_{n, 2π/3}) ≥ 2`). -/
theorem odd_selmerRankPi3_of_admissible_thirteen {n : ℕ} (hn : AdmissiblePi3 13 n) :
    Odd (selmerRankPi3 n) ∧ 1 ≤ selmerRankPi3 n ∧ 8 ≤ selmerCardPi3 n := by
  obtain ⟨hpar, _, _⟩ := selmerPlusSubmodule_finrank_parity_and_card (t := pi3ThreeVec n)
    (pi3Laplacian_isSymm hn) (pi3Laplacian_mulVec_one n)
  have hsum := sum_pi3ThreeVec_eq (Or.inr rfl) hn
  have hne5 : (13 : ℕ) ≠ 5 := by decide
  simp only [hne5, ↓reduceIte] at hsum
  have hev : Even (Module.finrank (ZMod 2)
      (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))) := hpar.mpr hsum
  obtain ⟨hsc, hrnk⟩ := selmerCardPi3_eq_four_mul_two_pow (Or.inr rfl) hn
  rw [← hrnk] at hev
  have hodd : Odd (selmerRankPi3 n) := by
    rcases hev with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    exact ⟨m - 1, by omega⟩
  have hge1 : 1 ≤ selmerRankPi3 n := by
    rcases hodd with ⟨k, hk⟩; omega
  have hge8 : 8 ≤ selmerCardPi3 n := by
    rw [hsc]
    have : 2 ^ 1 ≤ 2 ^ selmerRankPi3 n := Nat.pow_le_pow_right (by decide) hge1
    omega
  exact ⟨hodd, hge1, hge8⟩

end TruthMines.Pi3CongruentSelmerAsymptotics
