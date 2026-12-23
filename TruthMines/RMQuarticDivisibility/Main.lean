module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.RMQuarticDivisibility.LocalDivisibility

/-!
# Saller Conjecture 6.10 and Twisted-Secant Bounds Across All RM Lattices

K. Saller (*The semiregularity step in Markman's approach to Weil classes for quartic CM fields*,
`DOI: 10.5281/zenodo.23682740`, October 2026, Sections 5–6) considers a real quadratic field `F`
of discriminant `d_F` with embeddings `σ₁, σ₂ : F ↪ ℝ`, a nondegenerate `F`-bilinear alternating
form `E` on `F⁴` with real `2`-forms `Θ_k(u, v) = σ_k(E(u, v))`, and a full `ℤ`-lattice `Λ ⊂ F⁴`
with orientation scalar `ϖ = (Θ₁² ∧ Θ₂²)(b₀, …, b₇)` (`§2, p. 6; §5, p. 29`). On the
`9`-dimensional `ℚ`-subspace `R ⊂ ⋀^{ev}(F⁴ ⊗_ℚ ℝ)*` of classes
`c = ∑_{0 ≤ i, j ≤ 2} σ₁(x_{ij}) Θ₁^i ∧ Θ₂^j` (`x_{ji} = x̄_{ij}`), let
`L_R(Λ) = R ∩ ⋀^{ev} Λ*` denote the subset of degreewise `ℤ`-valued classes on `Λ` (`§6.2, p. 34`).
In the surface algebra `H_F = F[a₁, a₂]/(a₁², a₂²)` (`H = {c₀₀, c₁₁ ∈ ℚ, c₀₁ = c̄₁₀} ⊂ H_F`,
pairing `b(1, a₁ a₂) = 1`, `b(a₁, a₂) = -1`, ring map `S(Θ_k) = a_k ⊗ 1 + 1 ⊗ a_k`), contracting
`S(c) ∈ H ⊗ H` with `b` in the second factor defines `ε(c) ∈ End_ℚ(H)` and the quartic invariant
(`§6.1, p. 33`, `Lemma 6.3`):

  `Π(c) = (ϖ² / 4) det ε(c)`,   `χ(c) = (ϖ / 4) tr(ε(c)²)`.

Saller proved `Π(L_R(Λ)) ⊂ 4 d_F ℤ` when `Λ` is locally split (`Theorem 6.5, p. 34`), exhibited
full lattices `Λ = (ℤ + f 𝓞_F)⁴` (`f > 1`) that fail local splitting (`Lemma 6.9, p. 35`), and
posed:

> **Conjecture 6.10 (`p. 35`).** *"`Π(L_R(Λ)) ⊂ 4 d_F ℤ` for every lattice `Λ`; hence Theorem 6.7
> holds on every abelian fourfold with real multiplication."*

In `§6.3, p. 37`, Saller proves the companion non-biquadratic bound (`Theorem 6.13`) under the same
`Λ is locally split` hypothesis via `Theorem 6.5` alone (*"`χ` is even (Lemma 5.1) and
`Π ∈ 4 d_F ℤ` by Theorem 6.5, which concerns all of `L_R(Λ)`. So `χ = a + b ≥ 2 √(a b) = 2 √Π ≥
2 √(4 d_F)`"*, used jointly with `Theorem 6.7` in `Corollary 6.16, pp. 38–39`).

Earlier, Bhattacharjee–Mandal–Bhattacharya (`DOI: 10.5281/zenodo.23227940, Lemma 19.35 &
Proposition 19.36`; compare Bhattacharjee–Bhattacharya,
`DOI: 10.20944/preprints202611.0672.v1, Lemma 27` and Saller `Remark 6.6, p. 34`) characterized
integral classes `v = ∑_{a,b} V_{ab} θ₁^a θ₂^b / (a! b!) ∈ R` on **principally polarized** abelian
fourfolds with real multiplication by the **maximal order** `𝓞_{F₀}` via the congruence
`V_{11} ≡ V_{20} (mod 𝔡_{F₀})` (which on pure degree-four classes implies
`d_{F₀} ∣ (N_{F₀/ℚ}(V_{20}) - V_{11}²)`), whereas Saller's `Theorem 6.5` extended `4 d_F ∣ Π(c)`
to all locally split lattices.

This module proves the forward value-subgroup reduction `Π(L_R(Λ)) ⊂ 4 ⟨D(L_R⁴(Λ))⟩_ℤ` across
**all** full `ℤ`-lattices `Λ ⊂ F⁴` (without assuming principal polarization, `𝓞_F`-stability,
order-stability, or local splitting), proves **Conjecture 6.10**, and removes the `locally split`
hypothesis from **Theorems 6.7 and 6.13**:

1. `poincare_dual_bridge_core` (from `ExteriorBridge`): forward value-subgroup reduction
   `Π(c) = 4 m` with `m ∈ ⟨D(L_R⁴(Λ))⟩_ℤ` (and `χ(c) ∈ 2ℤ`) for every `c ∈ L_R(Λ)`.
2. `saller_conjecture_6_10`: Proof of Saller's Conjecture 6.10 (`4 d_F ∣ Π(c)` for every
   `c ∈ L_R(Λ)` on every full `ℤ`-lattice `Λ ⊂ F⁴`).
3. `scaleThetaMatrix`, `isTwistedCMSecantClass_iff_untwisted_mul_sq`,
   `saller_theorem_6_7_all_lattices`, and `saller_theorem_6_13_all_lattices`: Forward rescaling
   `e^{-L_h} B(Θ_f, q) = e^{-L_h} B(Θ, q f²)` (`Lemma 6.2(e), p. 32` and `p. 36`) and extensions
   of Saller's Theorems 6.7 (`pp. 34–35`) and 6.13 (`p. 37`) to all full lattices `Λ ⊂ F⁴` with
   `ϖ > 0`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.RMQuarticDivisibility

open scoped BigOperators Matrix

/-! ### Part 1: Proof of Saller Conjecture 6.10 -/

/-- **Saller Conjecture 6.10** (`DOI: 10.5281/zenodo.23682740, p. 35`):
for every real quadratic field `F`, every nondegenerate `F`-bilinear alternating form `E` on `F⁴`,
every full `ℤ`-lattice `Λ ⊂ F⁴`, and every exterior-integral class `c ∈ L_R(Λ)`,
`Π(c) ∈ 4 d_F ℤ`. -/
theorem saller_conjecture_6_10
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F)
    (hint : c.IsIntegralOn L) :
    ∃ k : ℤ, c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ) := by
  obtain ⟨m, hm_mem, hm_eq⟩ := (poincare_dual_bridge_core L c hint).2
  have hdvd : NumberField.discr F ∣ m := by
    refine AddSubgroup.closure_induction
      (p := fun x _ => NumberField.discr F ∣ x)
      (fun x hx => ?_) (dvd_zero _) (fun _ _ _ _ hx hy => dvd_add hx hy)
      (fun _ _ hx => hx.neg_right) hm_mem
    rcases hx with ⟨C, _hpure, hCint, hCeq⟩
    obtain ⟨k, hk⟩ := saller_theorem_5_6_deg4_divisibility L C hCint
    have hcast : (x : ℝ) = ((NumberField.discr F * k : ℤ) : ℝ) := by
      simpa using hCeq.symm.trans hk
    exact ⟨k, Int.cast_injective hcast⟩
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  rw [hm_eq]
  push_cast
  ring

/-! ### Part 2: Forward `Θ_f` Rescaling, Twist Invariance, and All-Lattices Theorems 6.7 & 6.13 -/

/-- Twisting matrix `E_h` of `exp(-L_h)` in Saller's Hermitian model (`Lemma 6.2(b), p. 32`). -/
def twistMatrix {F : Type*} [Field F] (h : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0;
     -h, 1, 0;
     h ^ 2 / 2, -h, 1]

/-- Forward rescaling `x_{i,j} ↦ f^i (qConj f)^j x_{i,j}` on `R` expressing a class in
`Θ_f = (σ₁(f) Θ₁, σ₂(f) Θ₂)` in terms of the fixed basis `(Θ₁, Θ₂)` (`Saller Lemma 6.2(e), p. 32`,
realizing `B(Θ_f, q) = B(Θ, q f²)`). -/
def scaleThetaMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (f : F) (X : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => f ^ i.val * qConj f ^ j.val * X i j

/-- Untwisted secant matrix of `c₀ ∈ B(Θ, q)` for `q ∈ F`, matching the displayed `3 × 3` matrix
on `Saller §6.3, p. 36` (`[[c₀₀, c₀₁, -c₀₀ σ(q)/2], [σ(c₀₁), c₁₁, -σ(c₀₁ q)/2],
[-c₀₀ q/2, -c₀₁ q/2, c₀₀ N(q)/4]]`, reducing to `Lemma 6.2(c), p. 32` when `q ∈ ℚ`):
parameterized by `r = c₀₀ ∈ ℚ`, `c₁₁ ∈ ℚ`, and `c₀₁ ∈ F`. -/
def untwistedCMSecantMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (q : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) : Matrix (Fin 3) (Fin 3) F :=
  let r := algebraMap ℚ F c₀₀
  let m := algebraMap ℚ F c₁₁
  !![r,               c₀₁,                  -(r * qConj q) / 2;
     qConj c₀₁,       m,                    -(qConj (c₀₁ * q)) / 2;
     -(r * q) / 2,    -(c₀₁ * q) / 2,       r * (q * qConj q) / 4]

/-- Identity scaling `scaleThetaMatrix 1 X = X`. -/
lemma scaleThetaMatrix_one {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (X : Matrix (Fin 3) (Fin 3) F) :
    scaleThetaMatrix (1 : F) X = X := by
  have hc1 : qConj (1 : F) = 1 := by
    simpa using qConj_ratCast hdeg 1
  ext i j
  dsimp [scaleThetaMatrix]
  rw [hc1, one_pow, one_pow, one_mul, one_mul]

/-- Exact Saller `Lemma 6.2(e)` identity: forward `Θ_f` rescaling maps `untwistedCMSecantMatrix q`
onto `untwistedCMSecantMatrix (q * f ^ 2)`. -/
lemma scaleThetaMatrix_untwistedCMSecantMatrix {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (f q : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) :
    scaleThetaMatrix f (untwistedCMSecantMatrix q c₀₀ c₁₁ c₀₁) =
      untwistedCMSecantMatrix (q * f ^ 2) c₀₀ (qNorm f * c₁₁) (c₀₁ * qConj f) := by
  have hmul : ∀ a b : F, qConj (a * b) = qConj a * qConj b :=
    qConj_mul_of_embeddings σ₁ σ₂ hconj
  have hpow2 : ∀ a : F, qConj (a ^ 2) = qConj a ^ 2 := by
    intro a; rw [sq, sq, hmul]
  have hcc : qConj (qConj f) = f := qConj_qConj hdeg f
  have hnorm : (qNorm f : F) = f * qConj f := by
    simpa using algebraMap_qNorm hdeg σ₁ σ₂ hconj f
  ext i j
  fin_cases i <;> fin_cases j <;>
    { simp [scaleThetaMatrix, untwistedCMSecantMatrix, hmul, hpow2, hcc]
      try rw [← hnorm]
      try simp
      try ring }

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` for `q, h, f ∈ F` (`Saller §6, pp. 32, 36`). -/
def IsTwistedCMSecantClass {F : Type*} [Field F] [NumberField F]
    (f h q : F) (c : HermitianModelClass F) : Prop :=
  ∃ (c₀₀ c₁₁ : ℚ) (c₀₁ : F),
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat = Eh * scaleThetaMatrix f (untwistedCMSecantMatrix q c₀₀ c₁₁ c₀₁) * EhConjT

/-- Saller's secant-space rescaling equivalence `e^{-L_h} B(Θ_f, q) = e^{-L_h} B(Θ, q f²)` for all
`f ≠ 0` (`Saller Lemma 6.2(e) & p. 36`). -/
theorem isTwistedCMSecantClass_iff_untwisted_mul_sq
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) {f : F} (hf : f ≠ 0) (h q : F) (c : HermitianModelClass F) :
    IsTwistedCMSecantClass f h q c ↔ IsTwistedCMSecantClass 1 h (q * f ^ 2) c := by
  have hcf_ne : qConj f ≠ 0 := by
    intro h0
    have h2 : L.σ₂ f = 0 := by rw [L.σ₂_eq_conj, h0, map_zero]
    exact hf ((map_eq_zero L.σ₂).mp h2)
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, map_zero] at hprod
    exact (mul_eq_zero.mp hprod.symm).elim hf hcf_ne
  constructor
  · rintro ⟨c₀₀, c₁₁, c₀₁, hmat⟩
    refine ⟨c₀₀, qNorm f * c₁₁, c₀₁ * qConj f, ?_⟩
    rw [scaleThetaMatrix_one L.finrank_eq_two,
      ← scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj]
    exact hmat
  · rintro ⟨c₀₀, c₁₁', c₀₁', hmat⟩
    refine ⟨c₀₀, (qNorm f)⁻¹ * c₁₁', c₀₁' * (qConj f)⁻¹, ?_⟩
    rw [scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj,
      ← mul_assoc (qNorm f), mul_inv_cancel₀ hnf_ne, one_mul,
      mul_assoc c₀₁', inv_mul_cancel₀ hcf_ne, mul_one]
    rw [scaleThetaMatrix_one L.finrank_eq_two] at hmat
    exact hmat

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` off the two twisted rational secant planes
`e^{-L_h} (P ∪ P̃)` for `q ∈ ℚ_{>0}` (`Saller Lemma 6.2(c), p. 32`, where `r = x + z`,
`v = z - x`, `c₁₁ = q v`, and `c₀₁ = σ(g)`, and `Theorem 6.7, pp. 34–35`). -/
def IsTwistedRationalSecantOffPlanes {F : Type*} [Field F] [NumberField F]
    (f h : F) (q : ℚ) (c : HermitianModelClass F) : Prop :=
  ∃ (x z : ℚ) (g : F),
    let r : ℚ := x + z
    let c₁₁ : ℚ := q * (z - x)
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat =
      Eh * scaleThetaMatrix f (untwistedCMSecantMatrix (algebraMap ℚ F q) r c₁₁ (qConj g)) * EhConjT ∧
    ¬ (x = 0 ∧ g + qConj g = 0) ∧
    ¬ (z = 0 ∧ g - qConj g = 0)

/-- `4 × 4` surface-model twist matrix `T(h₁, h₂)` on `(1, a₁, a₂, a₁ a₂)` corresponding to `E_h`. -/
private def surfaceTwistMat (h₁ h₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,       0,   0,   0;
     -h₁,     1,   0,   0;
     -h₂,     0,   1,   0;
     h₁ * h₂, -h₂, -h₁, 1]

private lemma surfaceTwistMat_mul_neg (h₁ h₂ : ℝ) :
    surfaceTwistMat h₁ h₂ * surfaceTwistMat (-h₁) (-h₂) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp
      try ring }

private lemma surfaceTwistMat_neg_mul (h₁ h₂ : ℝ) :
    surfaceTwistMat (-h₁) (-h₂) * surfaceTwistMat h₁ h₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp
      try ring }

private lemma surfaceTwistMat_transpose_mul_pairing (h₁ h₂ : ℝ) :
    (surfaceTwistMat h₁ h₂)ᵀ * HermitianModelClass.surfacePairingMatrix =
      HermitianModelClass.surfacePairingMatrix * surfaceTwistMat (-h₁) (-h₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat, HermitianModelClass.surfacePairingMatrix]
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp }

private lemma det_fin4_field {K : Type*} [CommRing K] (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
  change (-1 : K) ^ (0 : ℕ) * M 0 0 * _ + (-1 : K) ^ (1 : ℕ) * M 0 1 * _ +
    (-1 : K) ^ (2 : ℕ) * M 0 2 * _ + (-1 : K) ^ (3 : ℕ) * M 0 3 * _ = _
  ring

private lemma surfaceSymmetricMatrix_twist {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.surfaceSymmetricMatrix L =
      surfaceTwistMat (L.σ₁ h) (L.σ₂ h) *
        c₀.surfaceSymmetricMatrix L *
        (surfaceTwistMat (L.σ₁ h) (L.σ₂ h))ᵀ := by
  have hEntry : ∀ a b : Fin 3,
      L.σ₁ (c.mat a b) =
        ∑ l : Fin 3, ∑ k : Fin 3,
          L.σ₁ (twistMatrix h a k) * L.σ₁ (c₀.mat k l) * L.σ₂ (twistMatrix h b l) := by
    intro a b
    rw [hmat, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [L.σ₂_eq_conj, mul_assoc]
  have hs1_2 : L.σ₁ 2 = 2 := map_ofNat L.σ₁ 2
  have hs2_2 : L.σ₂ 2 = 2 := map_ofNat L.σ₂ 2
  have hc00 : L.σ₁ (c.mat 0 0) = L.σ₁ (c₀.mat 0 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]
  have hc10 : L.σ₁ (c.mat 1 0) = -L.σ₁ h * L.σ₁ (c₀.mat 0 0) + L.σ₁ (c₀.mat 1 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]
  have hc01 : L.σ₁ (c.mat 0 1) = -L.σ₂ h * L.σ₁ (c₀.mat 0 0) + L.σ₁ (c₀.mat 0 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]; ring
  have hc20 : L.σ₁ (c.mat 2 0) =
      (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) - L.σ₁ h * L.σ₁ (c₀.mat 1 0) + L.σ₁ (c₀.mat 2 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2]; ring
  have hc02 : L.σ₁ (c.mat 0 2) =
      (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) - L.σ₂ h * L.σ₁ (c₀.mat 0 1) + L.σ₁ (c₀.mat 0 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs2_2]; ring
  have hc11 : L.σ₁ (c.mat 1 1) =
      L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 0 0) - L.σ₂ h * L.σ₁ (c₀.mat 1 0) -
        L.σ₁ h * L.σ₁ (c₀.mat 0 1) + L.σ₁ (c₀.mat 1 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]; try ring
  have hc21 : L.σ₁ (c.mat 2 1) =
      -(L.σ₁ h) ^ 2 * L.σ₂ h / 2 * L.σ₁ (c₀.mat 0 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 1 0) - L.σ₂ h * L.σ₁ (c₀.mat 2 0) +
        (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 1) - L.σ₁ h * L.σ₁ (c₀.mat 1 1) + L.σ₁ (c₀.mat 2 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2]; ring
  have hc12 : L.σ₁ (c.mat 1 2) =
      -L.σ₁ h * (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 0 1) - L.σ₁ h * L.σ₁ (c₀.mat 0 2) +
        (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 1 0) - L.σ₂ h * L.σ₁ (c₀.mat 1 1) + L.σ₁ (c₀.mat 1 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs2_2]; ring
  have hc22 : L.σ₁ (c.mat 2 2) =
      (L.σ₁ h) ^ 2 * (L.σ₂ h) ^ 2 / 4 * L.σ₁ (c₀.mat 0 0) -
        (L.σ₁ h) ^ 2 * L.σ₂ h / 2 * L.σ₁ (c₀.mat 0 1) +
        (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 2) -
        L.σ₁ h * (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 1 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 1 1) -
        L.σ₁ h * L.σ₁ (c₀.mat 1 2) +
        (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 2 0) -
        L.σ₂ h * L.σ₁ (c₀.mat 2 1) + L.σ₁ (c₀.mat 2 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2, hs2_2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [HermitianModelClass.surfaceSymmetricMatrix, surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp [Matrix.mul_apply, Fin.sum_univ_four,
        hc00, hc10, hc01, hc20, hc02, hc11, hc21, hc12, hc22]
      try ring }

private lemma surfaceEndomorphism_twist {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.surfaceEndomorphism L =
      surfaceTwistMat (L.σ₁ h) (L.σ₂ h) *
        c₀.surfaceEndomorphism L *
        surfaceTwistMat (-L.σ₁ h) (-L.σ₂ h) := by
  dsimp [HermitianModelClass.surfaceEndomorphism]
  rw [surfaceSymmetricMatrix_twist L h c c₀ hmat, Matrix.mul_assoc,
    surfaceTwistMat_transpose_mul_pairing, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- `χ(c)` and `Π(c)` are invariant under twisting `c = E_h c₀ E_h^*` (`Saller Lemma 6.2(b)`). -/
lemma mukai_and_quartic_twist_invariant {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.mukaiSelfPairing L = c₀.mukaiSelfPairing L ∧
    c.quarticInvariant L = c₀.quarticInvariant L := by
  let T := surfaceTwistMat (L.σ₁ h) (L.σ₂ h)
  let Tinv := surfaceTwistMat (-L.σ₁ h) (-L.σ₂ h)
  let E₀ := c₀.surfaceEndomorphism L
  have hE : c.surfaceEndomorphism L = T * E₀ * Tinv :=
    surfaceEndomorphism_twist L h c c₀ hmat
  have hTinvT : Tinv * T = 1 := surfaceTwistMat_neg_mul (L.σ₁ h) (L.σ₂ h)
  have hTTinv : T * Tinv = 1 := surfaceTwistMat_mul_neg (L.σ₁ h) (L.σ₂ h)
  constructor
  · dsimp [HermitianModelClass.mukaiSelfPairing]
    congr 1
    have hsq : (T * E₀ * Tinv) * (T * E₀ * Tinv) = (T * (E₀ * E₀)) * Tinv := by
      calc (T * E₀ * Tinv) * (T * E₀ * Tinv)
          = T * E₀ * (Tinv * T) * E₀ * Tinv := by simp only [Matrix.mul_assoc]
        _ = (T * (E₀ * E₀)) * Tinv := by rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hE, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]
  · dsimp [HermitianModelClass.quarticInvariant]
    congr 1
    rw [hE, Matrix.det_mul, Matrix.det_mul]
    have hdet1 : T.det * Tinv.det = 1 := by
      rw [← Matrix.det_mul, hTTinv, Matrix.det_one]
    linear_combination E₀.det * hdet1

/-- `HermitianModelClass F` packaged from `untwistedCMSecantMatrix q' c₀₀ c₁₁ c₀₁`. -/
def mkUntwistedCMSecantClass {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (q' : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) : HermitianModelClass F where
  mat := untwistedCMSecantMatrix q' c₀₀ c₁₁ c₀₁
  isHerm i j := by
    have hmul : ∀ a b : F, qConj (a * b) = qConj a * qConj b :=
      qConj_mul_of_embeddings L.σ₁ L.σ₂ L.σ₂_eq_conj
    have hneg : ∀ a : F, qConj (-a) = -qConj a := by
      intro a; apply L.σ₁.injective; rw [← L.σ₂_eq_conj, map_neg, map_neg, L.σ₂_eq_conj]
    have hdiv : ∀ a : F, ∀ n : ℚ, qConj (a / algebraMap ℚ F n) = qConj a / algebraMap ℚ F n := by
      intro a n
      rw [div_eq_mul_inv, hmul]
      have hinv : qConj (algebraMap ℚ F n)⁻¹ = (algebraMap ℚ F n)⁻¹ := by
        by_cases hn : n = 0
        · subst hn; simp [qConj_zero]
        · apply L.σ₁.injective
          rw [← L.σ₂_eq_conj, map_inv₀, map_inv₀, map_algebraMap_rat, map_algebraMap_rat]
      rw [hinv, ← div_eq_mul_inv]
    have hr : qConj (algebraMap ℚ F c₀₀) = algebraMap ℚ F c₀₀ :=
      qConj_ratCast L.finrank_eq_two c₀₀
    have hm : qConj (algebraMap ℚ F c₁₁) = algebraMap ℚ F c₁₁ :=
      qConj_ratCast L.finrank_eq_two c₁₁
    have hcc : ∀ a : F, qConj (qConj a) = a := qConj_qConj L.finrank_eq_two
    have h2 : (2 : F) = algebraMap ℚ F 2 := by simp
    have h4 : (4 : F) = algebraMap ℚ F 4 := by simp
    have hv0 : ∀ (a b c : F), ![a, b, c] 0 = a := fun _ _ _ => rfl
    have hv1 : ∀ (a b c : F), ![a, b, c] 1 = b := fun _ _ _ => rfl
    have hv2 : ∀ (a b c : F), ![a, b, c] 2 = c := fun _ _ _ => rfl
    fin_cases i <;> fin_cases j <;>
      { dsimp [untwistedCMSecantMatrix]
        repeat (first | rw [hv0] | rw [hv1] | rw [hv2])
        try rw [h2]
        try rw [h4]
        repeat rw [hdiv]
        repeat rw [hneg]
        repeat rw [hmul]
        try rw [hr]
        try rw [hm]
        repeat rw [hcc]
        first | done | ring }

private lemma untwisted_mukai_and_quartic_formulas {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (q' : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) :
    let c₀ := mkUntwistedCMSecantClass L q' c₀₀ c₁₁ c₀₁
    let W := L.varpi / 4
    let q₁ := L.σ₁ q'
    let q₂ := L.σ₂ q'
    let r := (c₀₀ : ℝ)
    let m := (c₁₁ : ℝ)
    let c₁ := L.σ₁ c₀₁
    let c₂ := L.σ₂ c₀₁
    c₀.mukaiSelfPairing L =
      4 * W * (q₁ * c₁ ^ 2 + q₂ * c₂ ^ 2 + m ^ 2 + q₁ * q₂ * r ^ 2) ∧
    c₀.quarticInvariant L =
      4 * W ^ 2 *
        ((q₁ * c₁ ^ 2 + q₂ * c₂ ^ 2 + m ^ 2 + q₁ * q₂ * r ^ 2) ^ 2 -
          4 * q₁ * q₂ * (m * r - c₁ * c₂) ^ 2) := by
  intro c₀ W q₁ q₂ r m c₁ c₂
  have hs2 : L.σ₁ 2 = 2 := map_ofNat L.σ₁ 2
  have hs4 : L.σ₁ 4 = 4 := map_ofNat L.σ₁ 4
  have hc_conj : L.σ₁ (qConj c₀₁) = L.σ₂ c₀₁ := (L.σ₂_eq_conj c₀₁).symm
  have hq_conj : L.σ₁ (qConj q') = L.σ₂ q' := (L.σ₂_eq_conj q').symm
  have hcq_conj : L.σ₁ (qConj (c₀₁ * q')) = L.σ₂ c₀₁ * L.σ₂ q' := by
    rw [← L.σ₂_eq_conj, map_mul]
  constructor
  · dsimp [HermitianModelClass.mukaiSelfPairing, HermitianModelClass.surfaceEndomorphism,
      HermitianModelClass.surfaceSymmetricMatrix, HermitianModelClass.surfacePairingMatrix,
      mkUntwistedCMSecantClass, untwistedCMSecantMatrix, c₀, W, q₁, q₂, r, m, c₁, c₂]
    rw [Matrix.trace, Fin.sum_univ_four]
    simp [hs2, hs4, hc_conj, hq_conj, hcq_conj]
    ring
  · dsimp [HermitianModelClass.quarticInvariant, W]
    rw [det_fin4_field (c₀.surfaceEndomorphism L)]
    dsimp [HermitianModelClass.surfaceEndomorphism, HermitianModelClass.surfaceSymmetricMatrix,
      HermitianModelClass.surfacePairingMatrix, mkUntwistedCMSecantClass,
      untwistedCMSecantMatrix, c₀, q₁, q₂, r, m, c₁, c₂]
    simp [hs2, hs4, hc_conj, hq_conj, hcq_conj]
    ring

/-- Any rational root of a monic quadratic `X² - S X + P = 0` with `S, P ∈ ℤ` is an integer. -/
private lemma int_of_rat_monic_quad {a : ℚ} (S P : ℤ)
    (h : a ^ 2 - (S : ℚ) * a + (P : ℚ) = 0) :
    ∃ z : ℤ, a = (z : ℚ) := by
  have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hnum_div : (a.num : ℚ) / (a.den : ℚ) = a := a.num_div_den
  have hmul : ((a.num ^ 2 : ℤ) : ℚ) =
      (((a.den : ℤ) * (S * a.num - P * (a.den : ℤ)) : ℤ) : ℚ) := by
    rw [← hnum_div] at h
    push_cast
    field_simp [hden_ne] at h
    linarith
  have hZ : a.num ^ 2 = (a.den : ℤ) * (S * a.num - P * (a.den : ℤ)) :=
    Int.cast_injective hmul
  have hdvd_nat : a.den ∣ a.num.natAbs ^ 2 := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd.mp ⟨S * a.num - P * (a.den : ℤ), hZ⟩
  have hcop : Nat.Coprime a.den (a.num.natAbs ^ 2) := a.reduced.symm.pow_right 2
  have hden1 : a.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  refine ⟨a.num, hnum_div.symm.trans ?_⟩
  rw [hden1, Nat.cast_one, div_one]

/-- **All-Lattices Saller Theorem 6.7** (`DOI: 10.5281/zenodo.23682740, pp. 34–35`,
removing the `Λ is locally split` hypothesis via `saller_conjecture_6_10`): on every full
`ℤ`-lattice `Λ ⊂ F⁴` with positively oriented `ϖ > 0` (no loss of generality on `Λ`, since
`ϖ ≠ 0` by `exists_rat_varpi_quarter` and swapping two `ℤ`-basis vectors flips the sign of `ϖ`
without changing `Λ` or `IsIntegralOn`), every integral class `c` of `e^{-L_h} B(Θ_f, q)`
(`q ∈ ℚ_{>0}`, `f ≠ 0`) outside `e^{-L_h} (P ∪ P̃)` decomposes as `χ(c) = 2 (a' + b') ≥ 12`
for positive integers `a', b' ≥ 1` with `d_F ∣ a' b'`. -/
theorem saller_theorem_6_7_all_lattices
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (hpos : 0 < L.varpi)
    (f h : F) (hf : f ≠ 0) (q : ℚ) (hq : 0 < q)
    (c : HermitianModelClass F)
    (hsec : IsTwistedRationalSecantOffPlanes f h q c)
    (hint : c.IsIntegralOn L) :
    ∃ a' b' : ℕ,
      1 ≤ a' ∧ 1 ≤ b' ∧
      (NumberField.discr F).natAbs ∣ a' * b' ∧
      c.mukaiSelfPairing L = (2 * (a' + b') : ℝ) ∧
      (12 : ℝ) ≤ c.mukaiSelfPairing L := by
  rcases hsec with ⟨x, z, g, hc_mat, hoffP, hoffPt⟩
  rw [scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj] at hc_mat
  let c₀ := mkUntwistedCMSecantClass L (algebraMap ℚ F q * f ^ 2)
    (x + z) (qNorm f * (q * (z - x))) (qConj g * qConj f)
  obtain ⟨hchi_tw, hpi_tw⟩ := mukai_and_quartic_twist_invariant L h c c₀ hc_mat
  obtain ⟨hchi₀, hpi₀⟩ := untwisted_mukai_and_quartic_formulas L
    (algebraMap ℚ F q * f ^ 2) (x + z) (qNorm f * (q * (z - x))) (qConj g * qConj f)
  dsimp only [c₀] at hchi_tw hpi_tw hchi₀ hpi₀
  obtain ⟨W_q, _, hvp⟩ := exists_rat_varpi_quarter L
  have hWq_pos : 0 < W_q := by
    have hR : (0 : ℝ) < (W_q : ℝ) := by linarith
    exact_mod_cast hR
  have hW_eq : L.varpi / 4 = (W_q : ℝ) := by linarith
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, map_zero] at hprod
    rcases mul_eq_zero.mp hprod.symm with h1 | h2
    · exact hf h1
    · apply hf
      rw [← qConj_qConj L.finrank_eq_two f, h2, qConj_zero]
  have hnf_sq_pos : 0 < (qNorm f) ^ 2 := sq_pos_of_ne_zero hnf_ne
  let tr_g : ℚ := Algebra.trace ℚ F g
  let diff_sq_g : ℚ := tr_g ^ 2 - 4 * qNorm g
  let a_q : ℚ := W_q * q * (qNorm f) ^ 2 * (4 * q * x ^ 2 + tr_g ^ 2)
  let b_q : ℚ := W_q * q * (qNorm f) ^ 2 * (4 * q * z ^ 2 + diff_sq_g)
  have htr_R : (tr_g : ℝ) = L.σ₁ g + L.σ₂ g :=
    trace_cast_real L.σ₁ L.σ₂ L.σ₂_eq_conj g
  have hnorm_g_R : (qNorm g : ℝ) = L.σ₁ g * L.σ₂ g :=
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj g
  have hnorm_f_R : (qNorm f : ℝ) = L.σ₁ f * L.σ₂ f :=
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
  have hdiff_R : (diff_sq_g : ℝ) = (L.σ₁ g - L.σ₂ g) ^ 2 := by
    dsimp [diff_sq_g]; push_cast; rw [htr_R, hnorm_g_R]; ring
  have ha_pos : 0 < a_q := by
    have h1 : 0 < 4 * q * x ^ 2 + tr_g ^ 2 := by
      by_cases hx0 : x = 0
      · have htr_ne : tr_g ≠ 0 := by
          intro h0
          apply hoffP
          refine ⟨hx0, ?_⟩
          dsimp [tr_g] at h0
          rw [add_qConj g, h0, map_zero]
        have : 0 < tr_g ^ 2 := sq_pos_of_ne_zero htr_ne
        rw [hx0]; linarith
      · have hx2 : 0 < 4 * q * x ^ 2 := mul_pos (mul_pos (by norm_num) hq) (sq_pos_of_ne_zero hx0)
        have htr2 : 0 ≤ tr_g ^ 2 := sq_nonneg tr_g
        linarith
    exact mul_pos (mul_pos (mul_pos hWq_pos hq) hnf_sq_pos) h1
  have hb_pos : 0 < b_q := by
    have h1_R : (0 : ℝ) < ((4 * q * z ^ 2 + diff_sq_g : ℚ) : ℝ) := by
      push_cast
      rw [hdiff_R]
      by_cases hz0 : z = 0
      · have hsub_ne : L.σ₁ g - L.σ₂ g ≠ 0 := by
          intro h0
          apply hoffPt
          refine ⟨hz0, ?_⟩
          have heq1 : L.σ₁ g = L.σ₁ (qConj g) := by
            rw [← L.σ₂_eq_conj]; linarith
          exact sub_eq_zero.mpr (L.σ₁.injective heq1)
        have : 0 < (L.σ₁ g - L.σ₂ g) ^ 2 := sq_pos_of_ne_zero hsub_ne
        rw [hz0]; norm_num; linarith
      · have hzR : (z : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hz0
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hz2 : (0 : ℝ) < 4 * (q : ℝ) * (z : ℝ) ^ 2 :=
          mul_pos (mul_pos (by norm_num) hqR) (sq_pos_of_ne_zero hzR)
        have hsq0 : 0 ≤ (L.σ₁ g - L.σ₂ g) ^ 2 := sq_nonneg _
        linarith
    have h1 : 0 < 4 * q * z ^ 2 + diff_sq_g := by exact_mod_cast h1_R
    exact mul_pos (mul_pos (mul_pos hWq_pos hq) hnf_sq_pos) h1
  have hcc_g : qConj (qConj g) = g := qConj_qConj L.finrank_eq_two g
  have hcc_f : qConj (qConj f) = f := qConj_qConj L.finrank_eq_two f
  have hs1g : L.σ₁ (qConj g) = L.σ₂ g := (L.σ₂_eq_conj g).symm
  have hs1f : L.σ₁ (qConj f) = L.σ₂ f := (L.σ₂_eq_conj f).symm
  have hs2g : L.σ₂ (qConj g) = L.σ₁ g := by rw [L.σ₂_eq_conj, hcc_g]
  have hs2f : L.σ₂ (qConj f) = L.σ₁ f := by rw [L.σ₂_eq_conj, hcc_f]
  have hchi_ab : c.mukaiSelfPairing L = 2 * ((a_q : ℝ) + (b_q : ℝ)) := by
    rw [hchi_tw, hchi₀, hW_eq]
    dsimp [a_q, b_q]
    push_cast
    rw [htr_R, hdiff_R, hnorm_f_R]
    simp only [map_mul, map_pow, map_algebraMap_rat, hs1g, hs1f, hs2g, hs2f]
    ring
  have hpi_ab : c.quarticInvariant L = 4 * ((a_q : ℝ) * (b_q : ℝ)) := by
    rw [hpi_tw, hpi₀, hW_eq]
    dsimp [a_q, b_q]
    push_cast
    rw [htr_R, hdiff_R, hnorm_f_R]
    simp only [map_mul, map_pow, map_algebraMap_rat, hs1g, hs1f, hs2g, hs2f]
    ring
  obtain ⟨m_chi, hm_chi⟩ := mukaiSelfPairing_even_int_of_isIntegralOn L c hint
  obtain ⟨k_pi, hk_pi⟩ := saller_conjecture_6_10 L c hint
  have hsum_Q : a_q + b_q = (m_chi : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith [hchi_ab, hm_chi]
  have hprod_Q : a_q * b_q = ((NumberField.discr F * k_pi : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith [hpi_ab, hk_pi]
  have hquad : a_q ^ 2 - (m_chi : ℚ) * a_q + ((NumberField.discr F * k_pi : ℤ) : ℚ) = 0 := by
    rw [← hsum_Q, ← hprod_Q]; ring
  obtain ⟨a_z, ha_z⟩ := int_of_rat_monic_quad m_chi (NumberField.discr F * k_pi) hquad
  let b_z : ℤ := m_chi - a_z
  have hb_z : b_q = (b_z : ℚ) := by
    dsimp [b_z]; push_cast; linarith [hsum_Q, ha_z]
  have haz_pos : 1 ≤ a_z := by
    have : (0 : ℚ) < (a_z : ℚ) := ha_z ▸ ha_pos
    have : (0 : ℤ) < a_z := by exact_mod_cast this
    omega
  have hbz_pos : 1 ≤ b_z := by
    have : (0 : ℚ) < (b_z : ℚ) := hb_z ▸ hb_pos
    have : (0 : ℤ) < b_z := by exact_mod_cast this
    omega
  let a' : ℕ := a_z.toNat
  let b' : ℕ := b_z.toNat
  have ha'_eq : (a' : ℤ) = a_z := Int.toNat_of_nonneg (by omega)
  have hb'_eq : (b' : ℤ) = b_z := Int.toNat_of_nonneg (by omega)
  have ha'_ge1 : 1 ≤ a' := by omega
  have hb'_ge1 : 1 ≤ b' := by omega
  have hprod_Z : (a' * b' : ℤ) = NumberField.discr F * k_pi := by
    have h1 : ((a_z * b_z : ℤ) : ℚ) = ((NumberField.discr F * k_pi : ℤ) : ℚ) := by
      rw [Int.cast_mul, ← ha_z, ← hb_z]; exact hprod_Q
    have h2 := Int.cast_injective h1
    simpa [ha'_eq, hb'_eq] using h2
  obtain ⟨hd_ge5, hd_mod4⟩ := five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj
  let d_nat : ℕ := (NumberField.discr F).natAbs
  have hd_nat_eq : (d_nat : ℤ) = NumberField.discr F :=
    Int.natAbs_of_nonneg (by omega)
  have hd_dvd : d_nat ∣ a' * b' := by
    have hdvdZ : (d_nat : ℤ) ∣ ((a' * b' : ℕ) : ℤ) := by
      rw [hd_nat_eq]
      exact ⟨k_pi, by simpa using hprod_Z⟩
    exact Int.natCast_dvd_natCast.mp hdvdZ
  have hchi_eq : c.mukaiSelfPairing L = (2 * (a' + b') : ℝ) := by
    rw [hchi_ab, ha_z, hb_z, ← ha'_eq, ← hb'_eq]
    push_cast
    ring
  have hab_ge6 : 6 ≤ a' + b' := by
    by_contra hlt
    have hd_ge5_nat : 5 ≤ d_nat := by omega
    have hprod_pos : 0 < a' * b' := Nat.mul_pos (by omega) (by omega)
    have hd_le_prod : d_nat ≤ a' * b' := Nat.le_of_dvd hprod_pos hd_dvd
    have hab_cases : (a' = 2 ∧ b' = 3) ∨ (a' = 3 ∧ b' = 2) := by
      have ha_le : a' ≤ 4 := by omega
      have hb_le : b' ≤ 4 := by omega
      interval_cases a' <;> interval_cases b' <;> omega
    have hprod6 : a' * b' = 6 := by
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hprod6] at hd_le_prod hd_dvd
    have hd6 : d_nat = 6 := by
      interval_cases d_nat
      · exfalso; norm_num at hd_dvd
      · rfl
    have hdiscr6 : NumberField.discr F = 6 := by omega
    rw [hdiscr6] at hd_mod4
    omega
  refine ⟨a', b', ha'_ge1, hb'_ge1, hd_dvd, hchi_eq, ?_⟩
  rw [hchi_eq]
  have : (6 : ℝ) ≤ (a' + b' : ℝ) := by exact_mod_cast hab_ge6
  linarith

/-- **All-Lattices Saller Theorem 6.13** (`DOI: 10.5281/zenodo.23682740, p. 37`,
removing the `Λ is locally split` hypothesis via `saller_conjecture_6_10`, which replaces Saller's
appeal to `Theorem 6.5` in the proof of `Theorem 6.13`): on every full `ℤ`-lattice `Λ ⊂ F⁴` with
positively oriented `ϖ > 0` (achievable on any full lattice by basis orientation), when `q ∈ F` is
totally positive and `N(q)` is not a rational square (`K = F(√(-q))` non-biquadratic), every
nonzero integral class `c` of `e^{-L_h} B(Θ_f, q)` (`f ≠ 0`) has `χ(c)` an even positive integer,
`Π(c) ∈ 4 d_F ℤ_{>0}`, and `χ(c) ≥ 4 √d_F` (hence `χ(c) ≥ 10`). -/
theorem saller_theorem_6_13_all_lattices
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (hpos : 0 < L.varpi)
    (f h q : F) (hf : f ≠ 0)
    (hq₁ : 0 < L.σ₁ q) (hq₂ : 0 < L.σ₂ q)
    (hnonbiq : ∀ r : ℚ, L.σ₁ (q * qConj q) ≠ (r : ℝ) ^ 2)
    (c : HermitianModelClass F) (hc : c.mat ≠ 0)
    (hsec : IsTwistedCMSecantClass f h q c)
    (hint : c.IsIntegralOn L) :
    (∃ m : ℤ, c.mukaiSelfPairing L = (2 * m : ℝ)) ∧
    (∃ k : ℤ, 1 ≤ k ∧ c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ)) ∧
    4 * Real.sqrt (NumberField.discr F : ℝ) ≤ c.mukaiSelfPairing L ∧
    (10 : ℝ) ≤ c.mukaiSelfPairing L := by
  have hsec1 := (isTwistedCMSecantClass_iff_untwisted_mul_sq L hf h q c).mp hsec
  rcases hsec1 with ⟨c₀₀, c₁₁, c₀₁, hc_mat⟩
  rw [scaleThetaMatrix_one L.finrank_eq_two] at hc_mat
  let q' : F := q * f ^ 2
  let c₀ := mkUntwistedCMSecantClass L q' c₀₀ c₁₁ c₀₁
  obtain ⟨hchi_tw, hpi_tw⟩ := mukai_and_quartic_twist_invariant L h c c₀ hc_mat
  obtain ⟨hchi₀, hpi₀⟩ := untwisted_mukai_and_quartic_formulas L q' c₀₀ c₁₁ c₀₁
  dsimp only [c₀] at hchi_tw hpi_tw hchi₀ hpi₀
  have hf₁_ne : L.σ₁ f ≠ 0 := (map_ne_zero L.σ₁).mpr hf
  have hf₂_ne : L.σ₂ f ≠ 0 := (map_ne_zero L.σ₂).mpr hf
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, Rat.cast_zero] at hR
    exact mul_ne_zero hf₁_ne hf₂_ne hR.symm
  have hq'₁ : 0 < L.σ₁ q' := by
    dsimp [q']; rw [map_mul, map_pow]
    exact mul_pos hq₁ (sq_pos_of_ne_zero hf₁_ne)
  have hq'₂ : 0 < L.σ₂ q' := by
    dsimp [q']; rw [map_mul, map_pow]
    exact mul_pos hq₂ (sq_pos_of_ne_zero hf₂_ne)
  have hnonbiq' : ∀ r : ℚ, L.σ₁ q' * L.σ₂ q' ≠ (r : ℝ) ^ 2 := by
    intro r hr
    apply hnonbiq (r / qNorm f)
    rw [map_mul, ← L.σ₂_eq_conj q]
    have hnf_R : (qNorm f : ℝ) = L.σ₁ f * L.σ₂ f :=
      qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    have hnfR_ne : (qNorm f : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnf_ne
    have hq'_prod : L.σ₁ q' * L.σ₂ q' = L.σ₁ q * L.σ₂ q * (qNorm f : ℝ) ^ 2 := by
      dsimp [q']; rw [map_mul, map_mul, map_pow, map_pow, hnf_R]; ring
    rw [hq'_prod] at hr
    push_cast
    field_simp [hnfR_ne]
    linarith
  let W := L.varpi / 4
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let sq₁ := Real.sqrt (L.σ₁ q')
  let sq₂ := Real.sqrt (L.σ₂ q')
  have hsq₁ : sq₁ ^ 2 = L.σ₁ q' := Real.sq_sqrt (le_of_lt hq'₁)
  have hsq₂ : sq₂ ^ 2 = L.σ₂ q' := Real.sq_sqrt (le_of_lt hq'₂)
  have hsq₁_pos : 0 < sq₁ := Real.sqrt_pos.mpr hq'₁
  have hsq₂_pos : 0 < sq₂ := Real.sqrt_pos.mpr hq'₂
  let rR := (c₀₀ : ℝ)
  let mR := (c₁₁ : ℝ)
  let c₁ := L.σ₁ c₀₁
  let c₂ := L.σ₂ c₀₁
  let A_plus : ℝ := (sq₁ * c₁ - sq₂ * c₂) ^ 2 + (mR + sq₁ * sq₂ * rR) ^ 2
  let A_minus : ℝ := (sq₁ * c₁ + sq₂ * c₂) ^ 2 + (mR - sq₁ * sq₂ * rR) ^ 2
  have hpi_fac : c.quarticInvariant L = 4 * W ^ 2 * (A_plus * A_minus) := by
    rw [hpi_tw, hpi₀]
    dsimp [W, A_plus, A_minus, rR, mR, c₁, c₂]
    have h1 : L.σ₁ q' = sq₁ ^ 2 := hsq₁.symm
    have h2 : L.σ₂ q' = sq₂ ^ 2 := hsq₂.symm
    rw [h1, h2]
    ring
  have hparams_nonzero : ¬ (c₀₀ = 0 ∧ c₁₁ = 0 ∧ c₀₁ = 0) := by
    rintro ⟨hr0, hm0, hc01⟩
    apply hc
    rw [hc_mat]
    have hzero_mat : untwistedCMSecantMatrix q' 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [untwistedCMSecantMatrix, qConj_zero]
    rw [hr0, hm0, hc01, hzero_mat, Matrix.mul_zero, Matrix.zero_mul]
  clear hc_mat c₀
  have hsq_zero_pair : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    have hu0 : u ^ 2 ≤ 0 := by linarith [sq_nonneg v]
    have hv0 : v ^ 2 ≤ 0 := by linarith [sq_nonneg u]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hu0 (sq_nonneg u)),
      sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg v))⟩
  have hA_plus_pos : 0 < A_plus := by
    by_contra hle
    push Not at hle
    have hsum0 : (sq₁ * c₁ - sq₂ * c₂) ^ 2 + (mR + sq₁ * sq₂ * rR) ^ 2 = 0 :=
      le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨h1, h2⟩ := hsq_zero_pair hsum0
    have hr0 : c₀₀ = 0 := by
      by_contra hr_ne
      have hrR_ne : rR ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
      have hprod_eq : sq₁ * sq₂ = -(mR / rR) := by
        field_simp [hrR_ne]; linarith
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((-c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by
        rw [← hsq₁, ← hsq₂]
        calc sq₁ ^ 2 * sq₂ ^ 2 = (sq₁ * sq₂) ^ 2 := by ring
          _ = (-(mR / rR)) ^ 2 := by rw [hprod_eq]
          _ = ((-c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by dsimp [mR, rR]; push_cast; ring
      exact hnonbiq' (-c₁₁ / c₀₀) hsq_eq
    have hm0 : c₁₁ = 0 := by
      have hmR0 : mR = 0 := by
        have : rR = 0 := by dsimp [rR]; rw [hr0]; simp
        rw [this, mul_zero, add_zero] at h2
        exact h2
      exact Rat.cast_injective (α := ℝ) (by simpa [mR] using hmR0)
    have hc01_0 : c₀₁ = 0 := by
      by_contra hc_ne
      have hc2_ne : c₂ ≠ 0 := (map_ne_zero L.σ₂).mpr hc_ne
      have hqc_eq : L.σ₁ (q' * c₀₁ ^ 2) = L.σ₂ (q' * c₀₁ ^ 2) := by
        simp only [map_mul, map_pow]
        have : sq₁ * c₁ = sq₂ * c₂ := by linarith
        calc L.σ₁ q' * c₁ ^ 2 = (sq₁ * c₁) ^ 2 := by rw [← hsq₁]; ring
          _ = (sq₂ * c₂) ^ 2 := by rw [this]
          _ = L.σ₂ q' * c₂ ^ 2 := by rw [← hsq₂]; ring
      have hqc_conj : qConj (q' * c₀₁ ^ 2) = q' * c₀₁ ^ 2 := by
        apply L.σ₁.injective
        rw [← L.σ₂_eq_conj, hqc_eq]
      let t_rat : ℚ := Algebra.trace ℚ F (q' * c₀₁ ^ 2) / 2
      have hqc_rat : q' * c₀₁ ^ 2 = algebraMap ℚ F t_rat := by
        have hadd := add_qConj (q' * c₀₁ ^ 2)
        rw [hqc_conj] at hadd
        dsimp [t_rat]
        apply L.σ₁.injective
        have h1 := congrArg L.σ₁ hadd
        simp only [map_add, map_div₀, map_algebraMap_rat, map_ofNat] at h1 ⊢
        linarith
      have hnc_ne : qNorm c₀₁ ≠ 0 := by
        intro h0
        have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        rw [h0, Rat.cast_zero] at hR
        exact mul_ne_zero ((map_ne_zero L.σ₁).mpr hc_ne) hc2_ne hR.symm
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((t_rat / qNorm c₀₁ : ℚ) : ℝ) ^ 2 := by
        have hs1 := congrArg L.σ₁ hqc_rat
        have hs2 := congrArg L.σ₂ hqc_rat
        simp only [map_mul, map_pow, map_algebraMap_rat] at hs1 hs2
        have hnc_R := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        have hncR_ne : (qNorm c₀₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnc_ne
        have hprod_t : L.σ₁ q' * L.σ₂ q' * (qNorm c₀₁ : ℝ) ^ 2 = (t_rat : ℝ) ^ 2 := by
          rw [hnc_R]
          calc L.σ₁ q' * L.σ₂ q' * (c₁ * c₂) ^ 2
              = (L.σ₁ q' * c₁ ^ 2) * (L.σ₂ q' * c₂ ^ 2) := by ring
            _ = (t_rat : ℝ) ^ 2 := by dsimp [c₁, c₂]; rw [hs1, hs2]; ring
        push_cast
        field_simp [hncR_ne]
        linarith
      exact hnonbiq' (t_rat / qNorm c₀₁) hsq_eq
    exact hparams_nonzero ⟨hr0, hm0, hc01_0⟩
  have hA_minus_pos : 0 < A_minus := by
    by_contra hle
    push Not at hle
    have hsum0 : (sq₁ * c₁ + sq₂ * c₂) ^ 2 + (mR - sq₁ * sq₂ * rR) ^ 2 = 0 :=
      le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨h1, h2⟩ := hsq_zero_pair hsum0
    have hr0 : c₀₀ = 0 := by
      by_contra hr_ne
      have hrR_ne : rR ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
      have hprod_eq : sq₁ * sq₂ = mR / rR := by
        field_simp [hrR_ne]; linarith
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by
        rw [← hsq₁, ← hsq₂]
        calc sq₁ ^ 2 * sq₂ ^ 2 = (sq₁ * sq₂) ^ 2 := by ring
          _ = (mR / rR) ^ 2 := by rw [hprod_eq]
          _ = ((c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by dsimp [mR, rR]; push_cast; ring
      exact hnonbiq' (c₁₁ / c₀₀) hsq_eq
    have hm0 : c₁₁ = 0 := by
      have hmR0 : mR = 0 := by
        have : rR = 0 := by dsimp [rR]; rw [hr0]; simp
        rw [this, mul_zero, sub_zero] at h2
        exact h2
      exact Rat.cast_injective (α := ℝ) (by simpa [mR] using hmR0)
    have hc01_0 : c₀₁ = 0 := by
      by_contra hc_ne
      have hc2_ne : c₂ ≠ 0 := (map_ne_zero L.σ₂).mpr hc_ne
      have hqc_eq : L.σ₁ (q' * c₀₁ ^ 2) = L.σ₂ (q' * c₀₁ ^ 2) := by
        simp only [map_mul, map_pow]
        have : sq₁ * c₁ = -(sq₂ * c₂) := by linarith
        calc L.σ₁ q' * c₁ ^ 2 = (sq₁ * c₁) ^ 2 := by rw [← hsq₁]; ring
          _ = (-(sq₂ * c₂)) ^ 2 := by rw [this]
          _ = L.σ₂ q' * c₂ ^ 2 := by rw [← hsq₂]; ring
      have hqc_conj : qConj (q' * c₀₁ ^ 2) = q' * c₀₁ ^ 2 := by
        apply L.σ₁.injective
        rw [← L.σ₂_eq_conj, hqc_eq]
      let t_rat : ℚ := Algebra.trace ℚ F (q' * c₀₁ ^ 2) / 2
      have hqc_rat : q' * c₀₁ ^ 2 = algebraMap ℚ F t_rat := by
        have hadd := add_qConj (q' * c₀₁ ^ 2)
        rw [hqc_conj] at hadd
        dsimp [t_rat]
        apply L.σ₁.injective
        have h1 := congrArg L.σ₁ hadd
        simp only [map_add, map_div₀, map_algebraMap_rat, map_ofNat] at h1 ⊢
        linarith
      have hnc_ne : qNorm c₀₁ ≠ 0 := by
        intro h0
        have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        rw [h0, Rat.cast_zero] at hR
        exact mul_ne_zero ((map_ne_zero L.σ₁).mpr hc_ne) hc2_ne hR.symm
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((t_rat / qNorm c₀₁ : ℚ) : ℝ) ^ 2 := by
        have hs1 := congrArg L.σ₁ hqc_rat
        have hs2 := congrArg L.σ₂ hqc_rat
        simp only [map_mul, map_pow, map_algebraMap_rat] at hs1 hs2
        have hnc_R := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        have hncR_ne : (qNorm c₀₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnc_ne
        have hprod_t : L.σ₁ q' * L.σ₂ q' * (qNorm c₀₁ : ℝ) ^ 2 = (t_rat : ℝ) ^ 2 := by
          rw [hnc_R]
          calc L.σ₁ q' * L.σ₂ q' * (c₁ * c₂) ^ 2
              = (L.σ₁ q' * c₁ ^ 2) * (L.σ₂ q' * c₂ ^ 2) := by ring
            _ = (t_rat : ℝ) ^ 2 := by dsimp [c₁, c₂]; rw [hs1, hs2]; ring
        push_cast
        field_simp [hncR_ne]
        linarith
      exact hnonbiq' (t_rat / qNorm c₀₁) hsq_eq
    exact hparams_nonzero ⟨hr0, hm0, hc01_0⟩
  have hpi_pos : 0 < c.quarticInvariant L := by
    rw [hpi_fac]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hW_pos)) (mul_pos hA_plus_pos hA_minus_pos)
  obtain ⟨m_chi, hm_chi⟩ := mukaiSelfPairing_even_int_of_isIntegralOn L c hint
  obtain ⟨k_pi, hk_pi⟩ := saller_conjecture_6_10 L c hint
  have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj).1
  have hk_ge1 : 1 ≤ k_pi := by
    have hpos_R : (0 : ℝ) < (4 * NumberField.discr F * k_pi : ℝ) := hk_pi ▸ hpi_pos
    have hd_pos_R : (0 : ℝ) < (4 * NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    have hk_pos_R : (0 : ℝ) < (k_pi : ℝ) := by nlinarith
    have hk_pos : (0 : ℤ) < k_pi := by exact_mod_cast hk_pos_R
    omega
  have hchi_nonneg : 0 ≤ c.mukaiSelfPairing L := by
    rw [hchi_tw, hchi₀]
    have h1 : 0 ≤ L.σ₁ q' * c₁ ^ 2 + L.σ₂ q' * c₂ ^ 2 + mR ^ 2 + L.σ₁ q' * L.σ₂ q' * rR ^ 2 := by
      positivity
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hW_pos)) h1
  have hchi_sq_ge : 4 * c.quarticInvariant L ≤ (c.mukaiSelfPairing L) ^ 2 := by
    have hdiff_nonneg :
        0 ≤ 64 * W ^ 2 * (L.σ₁ q' * L.σ₂ q') * (mR * rR - c₁ * c₂) ^ 2 := by
      positivity
    have hident : (c.mukaiSelfPairing L) ^ 2 - 4 * c.quarticInvariant L =
        64 * W ^ 2 * (L.σ₁ q' * L.σ₂ q') * (mR * rR - c₁ * c₂) ^ 2 := by
      rw [hchi_tw, hchi₀, hpi_tw, hpi₀]
      dsimp [W, rR, mR, c₁, c₂]
      ring
    exact sub_nonneg.mp (hident ▸ hdiff_nonneg)
  clear hchi_tw hpi_tw hchi₀ hpi₀ hpi_fac
  have hpi_ge_4d : 4 * (NumberField.discr F : ℝ) ≤ c.quarticInvariant L := by
    rw [hk_pi]
    have hkR : (1 : ℝ) ≤ (k_pi : ℝ) := by exact_mod_cast hk_ge1
    have hdR : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    nlinarith
  have hchi_sq_16d : (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2 ≤ (c.mukaiSelfPairing L) ^ 2 := by
    have hdR_nonneg : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    calc (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2
        = 16 * (Real.sqrt (NumberField.discr F : ℝ)) ^ 2 := by ring
      _ = 16 * (NumberField.discr F : ℝ) := by rw [Real.sq_sqrt hdR_nonneg]
      _ ≤ 4 * c.quarticInvariant L := by linarith
      _ ≤ (c.mukaiSelfPairing L) ^ 2 := hchi_sq_ge
  have hchi_ge_sqrt : 4 * Real.sqrt (NumberField.discr F : ℝ) ≤ c.mukaiSelfPairing L := by
    have hlhs_nonneg : 0 ≤ 4 * Real.sqrt (NumberField.discr F : ℝ) := by positivity
    nlinarith [sq_nonneg (c.mukaiSelfPairing L - 4 * Real.sqrt (NumberField.discr F : ℝ))]
  have hchi_ge_10 : (10 : ℝ) ≤ c.mukaiSelfPairing L := by
    have hdR5 : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
    have hsq80 : (80 : ℝ) ≤ (2 * (m_chi : ℝ)) ^ 2 := by
      rw [← hm_chi]
      have h16d : (80 : ℝ) ≤ 16 * (NumberField.discr F : ℝ) := by linarith
      have hdR_nonneg : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by linarith
      have hlhs_eq : (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2 =
          16 * (NumberField.discr F : ℝ) := by
        calc (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2
            = 16 * (Real.sqrt (NumberField.discr F : ℝ)) ^ 2 := by ring
          _ = 16 * (NumberField.discr F : ℝ) := by rw [Real.sq_sqrt hdR_nonneg]
      linarith
    have hm_nonneg : (0 : ℝ) ≤ (m_chi : ℝ) := by linarith [hchi_nonneg, hm_chi]
    have hm_gt4 : (4 : ℝ) < (m_chi : ℝ) := by nlinarith
    have hm_z_gt4 : (4 : ℤ) < m_chi := by exact_mod_cast hm_gt4
    have hm_z_ge5 : (5 : ℤ) ≤ m_chi := by omega
    have hm_R_ge5 : (5 : ℝ) ≤ (m_chi : ℝ) := by exact_mod_cast hm_z_ge5
    rw [hm_chi]
    linarith
  exact ⟨⟨m_chi, hm_chi⟩, ⟨k_pi, hk_ge1, hk_pi⟩, hchi_ge_sqrt, hchi_ge_10⟩

end TruthMines.RMQuarticDivisibility
