/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.GlobalMatchingElimination

/-!
# Localized First-Jet Handle Comparison Algebra and Horizontal Derivation `2^m` Kernel Splitting

Formalizes Pillar VII of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign,
machine-checking the algebraic engines and denominator audits of Part III–IV of OpenAI's December 4,
2026 manuscript (*Exotic four-spheres detected by Khovanov homology*, `X-jets.tex` §8,
`X-positive.tex` §10, and `X-close.tex` §§12.2–12.4) alongside Sections 9, 11–12 of Qiuyu Ren's
December 10, 2026 simplified draft:

1. **First-Jet Arc Translation Derivation, Cuff Torus-Weight Denominator Audit, and Transverse
   Band `SL₂(ℤ)` Shear Decomposition (`X-jets.tex` §8.2 & Theorem `thm:jet-handle`)**:
   * Constructs the arc-translation jet derivation `jetTraceDerivation` on `MvPolynomial ℕ R`
     (`∂(t_l) = (l + 1) t_{l+1}`) and proves `(jetTraceDerivation^[n]) (t₀) = n! · t_n`
     (`iterated_jetTraceDerivation_X_zero`), certifying that all higher squared-trace jets `t_n` are
     recovered from `t₀` in characteristic zero.
   * Formalizes `current_translation_injective` (`X-positive.tex` Lemma `lem:positive-current(1)`):
     any additive translation operator `∂_M` satisfying `[Y_{l+1}, ∂_M] = (l + 1) Y_l` on a
     torsion-free abelian group `M` with bounded-below current weights and `M^P = 0` is strictly
     injective.
   * **Denominator Audit of Cuff Torus-Weight Localizations (`X-jets.tex` Theorem `thm:jet-handle`
     proof)**: constructs the Chebyshev cuff-weight norm polynomials `cuffWeightNorm a ∈ R[X]`
     satisfying `(α^a - 1)(α^{-a} - 1) = cuffWeightNorm a (α + α⁻¹ + 2)`, proves that for every
     nonzero torus weight `a ≥ 1`, `cuffWeightNorm a` has `natDegree = a` and leading coefficient
     `-1` (`cuffWeightNorm_natDegree_and_coeff` — non-vanishing in **every** characteristic with no
     small-prime failure), and proves `cuffWeightNorm_ne_zero_of_transcendental`: none of the
     infinitely many cuff torus-weight denominators `cuffWeightNorm a (t_i)` (`a ≥ 1`) ever
     vanishes at any transcendental slot trace (in particular on every maximal-ideal residue field
     of `GlobalThreeBarChart`).
   * Proves `sl2_shear_odd_sector_decomposition` (`X-jets.tex` strictness of `S^* → S^#`): in any
     non-commutative ring `E` with `half + half = 1`, two square-zero shear nilpotents `U₀² = 0`,
     `V₀² = 0` satisfying the `SL₂(ℤ)` braid relation and `((1 + U₀)(1 + V₀)(1 + U₀))² = -1`
     automatically satisfy `U₀ + U₀ V₀ U₀ = 0`, `U₀ V₀ U₀ = -U₀`, `V₀ U₀ V₀ = -V₀`, and yield a
     complete orthogonal pair of idempotents `e₁ = -U₀ V₀`, `e₂ = -V₀ U₀` (`e₁ + e₂ = 1`) swapped
     isomorphically by `U₀` and `-V₀`.

2. **First-Jet Pole Removal for Horizontal Vectors (`X-positive.tex` Lemma `lem:positive-lattice`)**:
   * Proves `horizontal_first_jet_pole_step_descent` and `horizontal_first_jet_pole_complete_removal`:
     for any `A`-module `L` equipped with a Leibniz connection `∂_L` over `(A, ∂_A)` and a first-jet
     element `s ∈ A` acting injectively on `L` with `∂_A s` acting injectively on the torsion-free
     quotient `L / s L`, every horizontal fraction `y / s^m` (`s • ∂_L y = (m · ∂_A s) • y`) lies in
     the unlocalized lattice (`∃ y₀ ∈ L, y = s^m • y₀ ∧ ∂_L y₀ = 0`).

3. **Cable-Profile `2^m` Horizontal Kernel Splitting, Ray-to-Collision Restriction, and DVR
   Good-Reduction Torsion-Freeness (`X-positive.tex` Theorem `thm:positive-profiles`,
   `X-close.tex` Proposition `sew:product`, Corollary `cor:modular-integral`, Theorem `X:profile`)**:
   * Proves `derivation_eq_zero_of_involution` (`u² = 1 ⇒ ∂ u = 0` when `2` is invertible) and
     constructs the `2^m` sign-profile idempotents `signProfileIdempotent half v ε`
     (`ε ∈ Fin m → Bool`), proving horizontality (`∂ z_ε = 0`), idempotence, pairwise orthogonality,
     and partition of unity `∑_ε z_ε = 1`.
   * Proves the explicit `k`-linear isomorphism
     `horizontalKernelSignEquiv : ((Fin m → Bool) → k) ≃ₗ[k] LinearMap.ker profileDerivation`
     of dimension `Fintype.card (Fin m → Bool) = 2 ^ m`, together with surjectivity and vacuum
     preservation of the color-collision diagonal restriction `k^{\Omega^I} ↠ k^\Omega` and DVR
     uniformizer torsion-freeness / mod-`π` injection.
-/

open scoped Polynomial

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: First-Jet Arc Derivation, Cuff-Weight Denominator Audit, and Band Shears -/

section FirstJetHandleComparison

/-- The arc-translation derivation `∂` on the polynomial jet ring `MvPolynomial ℕ R`
(`X l` = `l`-th squared-trace jet `t_l` of `t(g(u)) = ∑_{l ≥ 0} t_l u^l`), defined by
`∂(t_l) = (l + 1) t_{l + 1}` (`X-jets.tex` Theorem `thm:jet-handle`(1)). -/
def jetTraceDerivation (R : Type*) [CommRing R] :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R (fun l : ℕ => ((l + 1 : ℕ) : MvPolynomial ℕ R) * MvPolynomial.X (l + 1))

@[simp]
theorem jetTraceDerivation_X (R : Type*) [CommRing R] (l : ℕ) :
    jetTraceDerivation R (MvPolynomial.X l) =
      ((l + 1 : ℕ) : MvPolynomial ℕ R) * MvPolynomial.X (l + 1) :=
  MvPolynomial.mkDerivation_X (R := R) _ l

/-- General `n`-fold arc-derivative shift `(∂^[n]) (t_l) = (∏_{j=0}^{n-1} (l + 1 + j)) · t_{l + n}`. -/
theorem iterated_jetTraceDerivation_X (R : Type*) [CommRing R] (n : ℕ) :
    ∀ l : ℕ,
      ((jetTraceDerivation R : MvPolynomial ℕ R → MvPolynomial ℕ R)^[n]) (MvPolynomial.X l) =
        ((∏ j ∈ Finset.range n, (l + 1 + j) : ℕ) : MvPolynomial ℕ R) *
          MvPolynomial.X (l + n) := by
  induction n with
  | zero =>
    intro l
    simp
  | succ n ih =>
    intro l
    rw [Function.iterate_succ_apply', ih l]
    have hnat : jetTraceDerivation R
        (((∏ j ∈ Finset.range n, (l + 1 + j) : ℕ) : MvPolynomial ℕ R) *
          MvPolynomial.X (l + n)) =
        ((∏ j ∈ Finset.range n, (l + 1 + j) : ℕ) : MvPolynomial ℕ R) *
          jetTraceDerivation R (MvPolynomial.X (l + n)) := by
      simp only [← nsmul_eq_mul, map_nsmul]
    have hidx : l + (n + 1) = l + n + 1 := by omega
    have hterm : l + 1 + n = l + n + 1 := by omega
    rw [hnat, jetTraceDerivation_X, Finset.prod_range_succ, hidx, hterm, Nat.cast_mul, mul_assoc]

/-- **Recovery of Higher Squared-Trace Jets from `t₀` (`X-jets.tex` Theorem `thm:jet-handle`(1))**:
`(∂^[n]) (t₀) = n! · t_n` in `MvPolynomial ℕ R`. -/
theorem iterated_jetTraceDerivation_X_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((jetTraceDerivation R : MvPolynomial ℕ R → MvPolynomial ℕ R)^[n]) (MvPolynomial.X 0) =
      (Nat.factorial n : MvPolynomial ℕ R) * MvPolynomial.X n := by
  have hfact : ∀ m : ℕ, (∏ j ∈ Finset.range m, (0 + 1 + j)) = Nat.factorial m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Nat.factorial_succ]
      ring
  simpa only [hfact n, zero_add] using iterated_jetTraceDerivation_X R n 0

/-- **Injectivity of the Disk Coefficient Translation `∂_M` (`X-positive.tex` Lemma `lem:positive-current`)**:
let `M` be a torsion-free abelian group equipped with an additive translation operator `∂M : M →+ M`
and current operators `Y : ℕ → ι → (M →+ M)` satisfying `[Y_{l+1, α}, ∂M] = (l + 1) • Y_{l, α}`,
bounded-below weight vanishing (`∀ v, ∃ L, ∀ l ≥ L, ∀ α, Y l α v = 0`), and trivial arc invariants
(`(∀ l α, Y l α v = 0) → v = 0`). Then `∂M` is injective. -/
theorem current_translation_injective {M ι : Type*} [AddCommGroup M]
    (dM : M →+ M) (Y : ℕ → ι → (M →+ M))
    (hcomm : ∀ (l : ℕ) (α : ι) (v : M),
      Y (l + 1) α (dM v) - dM (Y (l + 1) α v) = (l + 1) • Y l α v)
    (htorsionFree : ∀ (n : ℕ) (x : M), 1 ≤ n → n • x = 0 → x = 0)
    (hhigh : ∀ v : M, ∃ L : ℕ, ∀ (l : ℕ), L ≤ l → ∀ α : ι, Y l α v = 0)
    (hinv : ∀ v : M, (∀ (l : ℕ) (α : ι), Y l α v = 0) → v = 0) :
    Function.Injective dM := by
  have hzero_ker : ∀ v : M, dM v = 0 → v = 0 := by
    intro v hv
    obtain ⟨L, hL⟩ := hhigh v
    have hdesc : ∀ k : ℕ, ∀ α : ι, Y (L - k) α v = 0 := by
      intro k
      induction k with
      | zero =>
        intro α
        simpa using hL L (le_refl L) α
      | succ k ih =>
        intro α
        by_cases hk : k < L
        · have hsucc : L - (k + 1) + 1 = L - k := by omega
          have hc := hcomm (L - (k + 1)) α v
          rw [hsucc, hv, map_zero, ih α, map_zero, sub_self] at hc
          exact htorsionFree (L - k) (Y (L - (k + 1)) α v) (by omega) hc.symm
        · have h0 : L - (k + 1) = L - k := by omega
          rw [h0]
          exact ih α
    apply hinv v
    intro l α
    by_cases hl : l ≤ L
    · have heq : L - (L - l) = l := by omega
      rw [← heq]
      exact hdesc (L - l) α
    · exact hL l (by omega) α
  intro v₁ v₂ h12
  have hsub : dM (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
  exact sub_eq_zero.mp (hzero_ker (v₁ - v₂) hsub)

/-- Chebyshev trace polynomials `C_a(T) ∈ R[X]` expressing `α^a + α^{-a}` in terms of the squared
cuff trace `T = α + α⁻¹ + 2` (`C_0 = 2`, `C_1 = X - 2`, `C_{a+2} = (X - 2) C_{a+1} - C_a`). -/
def chebyshevCuffTrace {R : Type*} [CommRing R] : ℕ → R[X]
  | 0 => 2
  | 1 => Polynomial.X - 2
  | a + 2 => (Polynomial.X - 2) * chebyshevCuffTrace (a + 1) - chebyshevCuffTrace a

/-- The cuff torus-weight norm polynomial `N_a(T) := 2 - C_a(T) ∈ R[X]` inverted on single legs
in `X-jets.tex` Theorem `thm:jet-handle` (`N_1(T) = 4 - T`, `N_2(T) = 4 T - T²`, ...). -/
def cuffWeightNorm {R : Type*} [CommRing R] (a : ℕ) : R[X] :=
  2 - chebyshevCuffTrace a

private theorem chebyshevCuffTrace_eval_units_aux {A : Type*} [CommRing A] (α : Aˣ) :
    ∀ a : ℕ,
      Polynomial.eval ((↑α : A) + (↑(α⁻¹) : A) + 2) (chebyshevCuffTrace (R := A) a) =
        (↑(α ^ a) : A) + (↑((α⁻¹) ^ a) : A) ∧
      Polynomial.eval ((↑α : A) + (↑(α⁻¹) : A) + 2) (chebyshevCuffTrace (R := A) (a + 1)) =
        (↑(α ^ (a + 1)) : A) + (↑((α⁻¹) ^ (a + 1)) : A) := by
  intro a
  induction a with
  | zero =>
    constructor
    · simp [chebyshevCuffTrace]; ring
    · simp [chebyshevCuffTrace]
  | succ a ih =>
    refine ⟨ih.2, ?_⟩
    simp only [chebyshevCuffTrace, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, ih.1, ih.2]
    have h1 : (↑α : A) * (↑(α⁻¹) : A) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : (↑(α ^ (a + 2)) : A) = (↑α : A) * (↑(α ^ (a + 1)) : A) := by
      rw [pow_succ', Units.val_mul]
    have h3 : (↑((α⁻¹) ^ (a + 2)) : A) = (↑(α⁻¹) : A) * (↑((α⁻¹) ^ (a + 1)) : A) := by
      rw [pow_succ', Units.val_mul]
    have h4 : (↑α : A) * (↑((α⁻¹) ^ (a + 1)) : A) = (↑((α⁻¹) ^ a) : A) := by
      rw [pow_succ', Units.val_mul, ← mul_assoc, h1, one_mul]
    have h5 : (↑(α⁻¹) : A) * (↑(α ^ (a + 1)) : A) = (↑(α ^ a) : A) := by
      rw [pow_succ', Units.val_mul, ← mul_assoc, mul_comm (↑(α⁻¹) : A) (↑α : A), h1, one_mul]
    rw [h2, h3]
    linear_combination h4 + h5

/-- **Exact Cuff Torus-Weight Norm Factorization (`X-jets.tex` lines 978–985)**:
for every invertible eigenline ratio `α ∈ Aˣ` (`t₀ = α + α⁻¹ + 2`) and every weight `a ∈ ℕ`,
`(α^a - 1)(α^{-a} - 1) = 2 - α^a - α^{-a} = N_a(t₀)`. -/
theorem cuffWeightNorm_eval_units_eq {A : Type*} [CommRing A] (α : Aˣ) (a : ℕ) :
    ((↑(α ^ a) : A) - 1) * ((↑((α⁻¹) ^ a) : A) - 1) =
      Polynomial.eval ((↑α : A) + (↑(α⁻¹) : A) + 2) (cuffWeightNorm (R := A) a) := by
  have hinv : (↑(α ^ a) : A) * (↑((α⁻¹) ^ a) : A) = 1 := by
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  unfold cuffWeightNorm
  rw [Polynomial.eval_sub, Polynomial.eval_ofNat, (chebyshevCuffTrace_eval_units_aux α a).1]
  linear_combination hinv

private theorem chebyshevCuffTrace_coeff_top_aux {R : Type*} [CommRing R] :
    ∀ a : ℕ,
      ((∀ k : ℕ, a < k → (chebyshevCuffTrace (R := R) a).coeff k = 0) ∧
        (1 ≤ a → (chebyshevCuffTrace (R := R) a).coeff a = 1)) ∧
      ((∀ k : ℕ, a + 1 < k → (chebyshevCuffTrace (R := R) (a + 1)).coeff k = 0) ∧
        (chebyshevCuffTrace (R := R) (a + 1)).coeff (a + 1) = 1) := by
  have htwo_coeff : ∀ m : ℕ, 1 ≤ m → (2 : R[X]).coeff m = 0 := by
    intro m hm
    have h2 : (2 : R[X]) = Polynomial.C 2 := rfl
    rw [h2, Polynomial.coeff_C_of_ne_zero (by omega)]
  intro a
  induction a with
  | zero =>
    refine ⟨⟨?_, fun h => absurd h (by decide)⟩, ⟨?_, ?_⟩⟩
    · intro k hk
      exact htwo_coeff k (by omega)
    · intro k hk
      simp only [chebyshevCuffTrace, Polynomial.coeff_sub, Polynomial.coeff_X,
        htwo_coeff k (by omega)]
      have hne : 1 ≠ k := by omega
      simp [hne]
    · simp [chebyshevCuffTrace, htwo_coeff 1 (le_refl 1)]
  | succ a ih =>
    refine ⟨⟨ih.2.1, fun _ => ih.2.2⟩, ⟨?_, ?_⟩⟩
    · intro k hk
      rcases k with _ | m
      · omega
      · simp only [chebyshevCuffTrace, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_ofNat_mul]
        rw [ih.2.1 m (by omega), ih.2.1 (m + 1) (by omega), ih.1.1 (m + 1) (by omega)]
        ring
    · simp only [chebyshevCuffTrace, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_ofNat_mul]
      rw [ih.2.2, ih.2.1 (a + 2) (by omega), ih.1.1 (a + 2) (by omega)]
      ring

/-- **Degree, Leading Coefficient `-1`, and Universal Non-Vanishing of `cuffWeightNorm a`**:
over *every* nontrivial commutative ring `R` (regardless of characteristic) and for every nonzero
torus weight `a ≥ 1`, `cuffWeightNorm a ∈ R[X]` has `natDegree = a`, top coefficient `-1`, and
`cuffWeightNorm a ≠ 0`. -/
theorem cuffWeightNorm_natDegree_and_coeff {R : Type*} [CommRing R] [Nontrivial R]
    {a : ℕ} (ha : 1 ≤ a) :
    (cuffWeightNorm (R := R) a).natDegree = a ∧
      (cuffWeightNorm (R := R) a).coeff a = -1 ∧
      cuffWeightNorm (R := R) a ≠ 0 := by
  have h2a : (2 : R[X]).coeff a = 0 := by
    have h2 : (2 : R[X]) = Polynomial.C 2 := rfl
    rw [h2, Polynomial.coeff_C_of_ne_zero (by omega)]
  have htop := (chebyshevCuffTrace_coeff_top_aux (R := R) a).1
  have hca : (cuffWeightNorm (R := R) a).coeff a = -1 := by
    unfold cuffWeightNorm
    rw [Polynomial.coeff_sub, h2a, htop.2 ha, zero_sub]
  have hca_ne : (cuffWeightNorm (R := R) a).coeff a ≠ 0 := by
    rw [hca]
    exact neg_ne_zero.mpr one_ne_zero
  have hgt : ∀ k : ℕ, a < k → (cuffWeightNorm (R := R) a).coeff k = 0 := by
    intro k hk
    have h2k : (2 : R[X]).coeff k = 0 := by
      have h2 : (2 : R[X]) = Polynomial.C 2 := rfl
      rw [h2, Polynomial.coeff_C_of_ne_zero (by omega)]
    unfold cuffWeightNorm
    rw [Polynomial.coeff_sub, h2k, htop.1 k hk, sub_zero]
  have hle : (cuffWeightNorm (R := R) a).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hge : a ≤ (cuffWeightNorm (R := R) a).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hca_ne
  have hne : cuffWeightNorm (R := R) a ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hca_ne
    exact hca_ne rfl
  exact ⟨le_antisymm hle hge, hca, hne⟩

/-- **Global Pin Non-Vanishing Audit for All Infinitely Many Cuff Torus-Weight Denominators**:
over any field extension `L / F`, at any transcendental slot trace `t ∈ L` (`Transcendental F t`,
satisfied simultaneously by all four polygon traces `(t₀, t₁, t₂, t₃)` on every maximal-ideal
residue field of `GlobalThreeBarChart` via `global_three_bar_maximal_ideal_pin`),
`aeval t (cuffWeightNorm a) ≠ 0` for **every** nonzero weight `a ≥ 1`. -/
theorem cuffWeightNorm_ne_zero_of_transcendental
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {t : L} (ht : Transcendental F t) {a : ℕ} (ha : 1 ≤ a) :
    Polynomial.aeval t (cuffWeightNorm (R := F) a) ≠ 0 := by
  intro h0
  exact ht ⟨cuffWeightNorm (R := F) a, (cuffWeightNorm_natDegree_and_coeff ha).2.2, h0⟩

/-- Every coordinate `t i` of an `F`-algebraically independent family `t : ι → L` is
transcendental over `F`. -/
theorem transcendental_of_algebraicIndependent {ι F L : Type*} [CommRing F] [CommRing L]
    [Algebra F L] {t : ι → L} (hind : AlgebraicIndependent F t) (i : ι) :
    Transcendental F (t i) := by
  intro ⟨p, hp_ne, hp0⟩
  let liftX : F[X] →ₐ[F] MvPolynomial ι F := Polynomial.aeval (MvPolynomial.X i)
  have hret : (MvPolynomial.aeval (fun _ : ι => (Polynomial.X : F[X]))).comp liftX =
      AlgHom.id F F[X] := by
    ext
    simp [liftX]
  have hQ_ne : liftX p ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.aeval (fun _ : ι => (Polynomial.X : F[X]))) h0
    have h2 := AlgHom.congr_fun hret p
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
    rw [map_zero] at h1
    exact hp_ne (h2.symm.trans h1)
  have hev : MvPolynomial.aeval t (liftX p) = 0 := by
    have hcomp : (MvPolynomial.aeval t).comp liftX = Polynomial.aeval (t i) := by
      ext
      simp [liftX]
    simpa [← AlgHom.comp_apply, hcomp] using hp0
  exact hQ_ne ((algebraicIndependent_iff.mp hind) (liftX p) hev)

/-- **Simultaneous Global Pin & Cuff Torus-Weight Denominator Non-Vanishing Theorem**:
on every maximal-ideal residue field `L = B₃ ⧸ M` of `GlobalThreeBarChart` over `F`
(`(16 : F) ≠ 0`, `global_three_bar_maximal_ideal_pin`), in addition to all three `FrickeEq9` bar
relations and all leg, pants, and bar discriminants being nonzero, **every** cuff torus-weight
denominator `aeval (t i) (cuffWeightNorm a)` (`i : Fin 4`, `1 ≤ a`) inverted in `X-jets.tex`
Theorem `thm:jet-handle` is simultaneously nonzero in `L`. -/
theorem global_three_bar_pin_cuffWeightNorms_ne_zero.{u} (F : Type u) [Field F]
    (h16 : (16 : F) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L)
      (t : Fin 4 → L) (P_ab03 P_ab12 P_ab45 : L),
      AlgebraicIndependent F t ∧
      FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
      FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
      FrickeEq9 (t 2) (t 0) (t 3) P_ab45 ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 ∧
      (∀ (i : Fin 4) {a : ℕ}, 1 ≤ a →
        Polynomial.aeval (t i) (cuffWeightNorm (R := F) a) ≠ 0) := by
  obtain ⟨L, fL, algFL, t, P03, P12, P45, hind, h03, h12, h45, hleg, hpants, hd0, hd1, hd2⟩ :=
    exists_global_three_bar_pin_field F h16
  refine ⟨L, fL, algFL, t, P03, P12, P45, hind, h03, h12, h45, hleg, hpants, hd0, hd1, hd2, ?_⟩
  intro i a ha
  exact @cuffWeightNorm_ne_zero_of_transcendental F L _ fL algFL (t i)
    (@transcendental_of_algebraicIndependent (Fin 4) F L _ fL.toCommRing algFL t hind i) a ha

/-- **Explicit Quotient-Typed Cuff Torus-Weight Non-Vanishing on `GlobalThreeBarGeneric F ⧸ M`**:
for every maximal ideal `M` of `GlobalThreeBarGeneric F` (`(16 : F) ≠ 0`), every canonical polygon
residue trace `t i = globalThreeBarQuotientTrace F M i` (`i : Fin 4`) satisfies
`aeval (t i) (cuffWeightNorm a) ≠ 0` in `GlobalThreeBarGeneric F ⧸ M` for all `a ≥ 1`. -/
theorem global_three_bar_quotient_cuffWeightNorms_ne_zero.{u} (F : Type u) [Field F]
    (h16 : (16 : F) ≠ 0) (M : Ideal (GlobalThreeBarGeneric F)) (hM : M.IsMaximal)
    (i : Fin 4) {a : ℕ} (ha : 1 ≤ a) :
    @Polynomial.aeval F (GlobalThreeBarGeneric F ⧸ M) _ _ (globalThreeBarQuotientAlgebra F M)
      (globalThreeBarQuotientTrace F M i) (cuffWeightNorm (R := F) a) ≠ 0 := by
  have hind := (global_three_bar_quotient_pin F h16 M hM).1
  let fL : Field (GlobalThreeBarGeneric F ⧸ M) := Ideal.Quotient.field M
  let algFL : Algebra F (GlobalThreeBarGeneric F ⧸ M) := globalThreeBarQuotientAlgebra F M
  exact @cuffWeightNorm_ne_zero_of_transcendental F (GlobalThreeBarGeneric F ⧸ M) _ fL algFL
    (globalThreeBarQuotientTrace F M i)
    (@transcendental_of_algebraicIndependent (Fin 4) F (GlobalThreeBarGeneric F ⧸ M) _ _
      algFL (globalThreeBarQuotientTrace F M) hind i) a ha

/-- **Non-Commutative `SL₂(ℤ)` Band Shear Decomposition on the `(-I = -1)` Eigenspace
(`X-jets.tex` lines 1094–1112, Strictness of `S^* → S^#`)**:
in any (not necessarily commutative) ring `E` admitting `half ∈ E` with `half + half = 1`, let
`U₀, V₀ ∈ E` be square-zero shear nilpotents (`U₀² = 0`, `V₀² = 0`) whose unipotent shears
`1 + U₀`, `1 + V₀` satisfy the `SL₂(ℤ)` braid relation
`(1 + U₀)(1 + V₀)(1 + U₀) = (1 + V₀)(1 + U₀)(1 + V₀)` and act on the odd `(-I)`-sector by
`((1 + U₀)(1 + V₀)(1 + U₀))² = -1`. Then:
1. `U₀ + U₀ V₀ U₀ = 0` and `V₀ + V₀ U₀ V₀ = 0`,
2. `e₁ := -(U₀ V₀)` and `e₂ := -(V₀ U₀)` are orthogonal idempotents summing to `1`, and
3. `U₀` and `-V₀` compose to `e₁` and `e₂` in opposite orders (`U₀ (-V₀) = e₁`, `(-V₀) U₀ = e₂`). -/
theorem sl2_shear_odd_sector_decomposition {E : Type*} [Ring E]
    {half U₀ V₀ : E}
    (h2 : half + half = 1)
    (hU : U₀ * U₀ = 0)
    (hV : V₀ * V₀ = 0)
    (hbraid : (1 + U₀) * (1 + V₀) * (1 + U₀) = (1 + V₀) * (1 + U₀) * (1 + V₀))
    (hodd : ((1 + U₀) * (1 + V₀) * (1 + U₀)) * ((1 + U₀) * (1 + V₀) * (1 + U₀)) = -1) :
    let e₁ := -(U₀ * V₀)
    let e₂ := -(V₀ * U₀)
    U₀ + U₀ * V₀ * U₀ = 0 ∧
      V₀ + V₀ * U₀ * V₀ = 0 ∧
      e₁ * e₁ = e₁ ∧
      e₂ * e₂ = e₂ ∧
      e₁ * e₂ = 0 ∧
      e₂ * e₁ = 0 ∧
      e₁ + e₂ = 1 ∧
      U₀ * (-V₀) = e₁ ∧
      (-V₀) * U₀ = e₂ := by
  have hcancel2 : ∀ x : E, x + x = 0 → x = 0 := by
    intro x hx
    calc
      x = 1 * x := (one_mul x).symm
      _ = (half + half) * x := by rw [h2]
      _ = half * (x + x) := by rw [add_mul, ← mul_add]
      _ = 0 := by rw [hx, mul_zero]
  let S_op : E := (1 + U₀) * (1 + V₀) * (1 + U₀)
  let W : E := U₀ + U₀ * V₀ * U₀
  have hS_lhs : S_op = 1 + U₀ + V₀ + U₀ * V₀ + V₀ * U₀ + W := by
    dsimp only [S_op, W]
    simp only [mul_add, add_mul, mul_one, one_mul, hU, add_zero]
    abel
  have hS_rhs : (1 + V₀) * (1 + U₀) * (1 + V₀) =
      1 + U₀ + V₀ + U₀ * V₀ + V₀ * U₀ + (V₀ + V₀ * U₀ * V₀) := by
    simp only [mul_add, add_mul, mul_one, one_mul, hV, add_zero]
    abel
  have hW_eq : W = V₀ + V₀ * U₀ * V₀ := by
    have hb : 1 + U₀ + V₀ + U₀ * V₀ + V₀ * U₀ + W =
        1 + U₀ + V₀ + U₀ * V₀ + V₀ * U₀ + (V₀ + V₀ * U₀ * V₀) := by
      rw [← hS_lhs, ← hS_rhs]
      exact hbraid
    exact add_left_cancel hb
  have hUW : U₀ * W = 0 := by
    dsimp only [W]
    rw [mul_add, ← mul_assoc U₀ (U₀ * V₀) U₀, ← mul_assoc U₀ U₀ V₀, hU, zero_mul, zero_mul,
      add_zero]
  have hVW : V₀ * W = 0 := by
    rw [hW_eq, mul_add, ← mul_assoc V₀ (V₀ * U₀) V₀, ← mul_assoc V₀ V₀ U₀, hV, zero_mul,
      zero_mul, add_zero]
  have h1UW : (1 + U₀) * W = W := by rw [add_mul, one_mul, hUW, add_zero]
  have h1VW : (1 + V₀) * W = W := by rw [add_mul, one_mul, hVW, add_zero]
  have hSW : S_op * W = W := by
    dsimp only [S_op]
    rw [mul_assoc, mul_assoc, h1UW, h1VW, h1UW]
  have hW_zero : W = 0 := by
    have hsqW : (S_op * S_op) * W = W := by rw [mul_assoc, hSW, hSW]
    rw [hodd, neg_one_mul] at hsqW
    apply hcancel2 W
    calc
      W + W = (-W) + W := by nth_rw 1 [← hsqW]
      _ = 0 := neg_add_cancel W
  have hW2_zero : V₀ + V₀ * U₀ * V₀ = 0 := hW_eq ▸ hW_zero
  have hUVU : U₀ * V₀ * U₀ = -U₀ := eq_neg_of_add_eq_zero_right hW_zero
  have hVUV : V₀ * U₀ * V₀ = -V₀ := eq_neg_of_add_eq_zero_right hW2_zero
  dsimp only
  have he1_sq : (-(U₀ * V₀)) * (-(U₀ * V₀)) = -(U₀ * V₀) := by
    rw [neg_mul_neg, ← mul_assoc, hUVU, neg_mul]
  have he2_sq : (-(V₀ * U₀)) * (-(V₀ * U₀)) = -(V₀ * U₀) := by
    rw [neg_mul_neg, ← mul_assoc, hVUV, neg_mul]
  have he12 : (-(U₀ * V₀)) * (-(V₀ * U₀)) = 0 := by
    rw [neg_mul_neg, mul_assoc U₀ V₀ (V₀ * U₀), ← mul_assoc V₀ V₀ U₀, hV, zero_mul, mul_zero]
  have he21 : (-(V₀ * U₀)) * (-(U₀ * V₀)) = 0 := by
    rw [neg_mul_neg, mul_assoc V₀ U₀ (U₀ * V₀), ← mul_assoc U₀ U₀ V₀, hU, zero_mul, mul_zero]
  let r : E := 1 - (-(U₀ * V₀) + -(V₀ * U₀))
  have hr_eq : r = 1 + U₀ * V₀ + V₀ * U₀ := by
    dsimp only [r]; abel
  have hS_r : S_op = r + (U₀ + V₀) := by
    rw [hS_lhs, hW_zero, hr_eq]
    abel
  have hrU : r * U₀ = 0 := by
    rw [hr_eq, add_mul, add_mul, one_mul, hUVU, mul_assoc V₀ U₀ U₀, hU, mul_zero, add_zero,
      add_neg_cancel]
  have hUr : U₀ * r = 0 := by
    rw [hr_eq, mul_add, mul_add, mul_one, ← mul_assoc U₀ U₀ V₀, hU, zero_mul, add_zero,
      ← mul_assoc U₀ V₀ U₀, hUVU, add_neg_cancel]
  have hrV : r * V₀ = 0 := by
    rw [hr_eq, add_mul, add_mul, one_mul, mul_assoc U₀ V₀ V₀, hV, mul_zero, add_zero, hVUV,
      add_neg_cancel]
  have hVr : V₀ * r = 0 := by
    rw [hr_eq, mul_add, mul_add, mul_one, ← mul_assoc V₀ U₀ V₀, hVUV, ← mul_assoc V₀ V₀ U₀,
      hV, zero_mul, add_zero, add_neg_cancel]
  have hr_sq : r * r = r := by
    set p : E := U₀ * V₀ + V₀ * U₀
    have hp_sq : p * p = -p := by
      dsimp only [p]
      have h11 : (U₀ * V₀) * (U₀ * V₀) = -(U₀ * V₀) := by
        rw [← mul_assoc, hUVU, neg_mul]
      have h22 : (V₀ * U₀) * (V₀ * U₀) = -(V₀ * U₀) := by
        rw [← mul_assoc, hVUV, neg_mul]
      have h12 : (U₀ * V₀) * (V₀ * U₀) = 0 := by
        rw [mul_assoc U₀ V₀ (V₀ * U₀), ← mul_assoc V₀ V₀ U₀, hV, zero_mul, mul_zero]
      have h21 : (V₀ * U₀) * (U₀ * V₀) = 0 := by
        rw [mul_assoc V₀ U₀ (U₀ * V₀), ← mul_assoc U₀ U₀ V₀, hU, zero_mul, mul_zero]
      simp only [mul_add, add_mul, h11, h22, h12, h21]
      abel
    have hr_p : r = 1 + p := by rw [hr_eq]; dsimp only [p]; abel
    calc
      r * r = (1 + p) * (1 + p) := by rw [hr_p]
      _ = 1 + p + p + p * p := by
        simp only [mul_add, add_mul, mul_one, one_mul]
        abel
      _ = 1 + p := by rw [hp_sq]; abel
      _ = r := hr_p.symm
  have hUV_sq : (U₀ + V₀) * (U₀ + V₀) = r - 1 := by
    rw [hr_eq]
    simp only [mul_add, add_mul, hU, hV]
    abel
  have hS_sq : S_op * S_op = r + r - 1 := by
    rw [hS_r]
    simp only [mul_add, add_mul, hr_sq, hrU, hrV, hUr, hVr]
    have hsum_uv : (U₀ * U₀ + V₀ * U₀) + (U₀ * V₀ + V₀ * V₀) = (U₀ + V₀) * (U₀ + V₀) := by
      simp only [mul_add, add_mul]
    rw [add_zero, add_zero, zero_add, zero_add, hsum_uv, hUV_sq]
    abel
  have hr_zero : r = 0 := by
    have hrr : r + r = 0 := by
      have h1 : r + r - 1 = -1 := hS_sq ▸ hodd
      have h2eq := congrArg (fun z => z + 1) h1
      simpa [sub_add_cancel] using h2eq
    exact hcancel2 r hrr
  have he_sum : (-(U₀ * V₀)) + (-(V₀ * U₀)) = 1 :=
    (sub_eq_zero.mp hr_zero).symm
  exact ⟨hW_zero, hW2_zero, he1_sq, he2_sq, he12, he21, he_sum, mul_neg U₀ V₀, neg_mul V₀ U₀⟩

end FirstJetHandleComparison

/-! ## Section 2: First-Jet Pole Removal for Horizontal Vectors (`X-positive.tex` Lemma 10.3) -/

section HorizontalFirstJetPoleRemoval

/-- **Single-Step First-Jet Pole Descent for Horizontal Fractions
(`X-positive.tex` Lemma `lem:positive-lattice`)**:
let `L` be an `A`-module equipped with an additive connection `∂L : L →+ L` over `(A, ∂A : A →+ A)`
satisfying the Leibniz rule `∂L (a • y) = (∂A a) • y + a • ∂L y`. Suppose `s ∈ A` is a first-jet
denominator such that:
1. `s` acts injectively on `L`,
2. `∂A s` acts injectively on `L / s L` (`(∂A s) • y ∈ s • L → y ∈ s • L`), and
3. `L / s L` has no `ℤ`-torsion (`1 ≤ m → (m : A) • y ∈ s • L → y ∈ s • L`).
Then every pole-order-`(k + 1)` horizontal numerator `y ∈ L` satisfying
`s • ∂L y = (((k + 1 : ℕ) : A) * ∂A s) • y` is divisible by `s` (`y = s • y₁`) with reduced
horizontal numerator `s • ∂L y₁ = ((k : A) * ∂A s) • y₁`. -/
theorem horizontal_first_jet_pole_step_descent
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (dA : A →+ A) (dL : L →+ L)
    (hLeibniz : ∀ (a : A) (y : L), dL (a • y) = (dA a) • y + a • dL y)
    {s : A}
    (hs_inj : ∀ y : L, s • y = 0 → y = 0)
    (hds_reg : ∀ y : L, (∃ z : L, (dA s) • y = s • z) → (∃ w : L, y = s • w))
    (hchar0_mod : ∀ (m : ℕ) (y : L), 1 ≤ m →
      (∃ z : L, (m : A) • y = s • z) → (∃ w : L, y = s • w))
    {k : ℕ} {y : L}
    (hhor : s • dL y = (((k + 1 : ℕ) : A) * dA s) • y) :
    ∃ y₁ : L, y = s • y₁ ∧ s • dL y₁ = ((k : A) * dA s) • y₁ := by
  have hdiv_m : ∃ z : L, ((k + 1 : ℕ) : A) • ((dA s) • y) = s • z := by
    refine ⟨dL y, ?_⟩
    rw [← mul_smul]
    exact hhor.symm
  obtain ⟨z₁, hz₁⟩ := hchar0_mod (k + 1) ((dA s) • y) (by omega) hdiv_m
  obtain ⟨y₁, rfl⟩ := hds_reg y ⟨z₁, hz₁⟩
  refine ⟨y₁, rfl, ?_⟩
  have hexp : s • ((dA s) • y₁ + s • dL y₁ - (((k + 1 : ℕ) : A) * dA s) • y₁) = 0 := by
    rw [smul_sub, ← hLeibniz s y₁, hhor, ← mul_smul, ← mul_smul,
      mul_comm (((k + 1 : ℕ) : A) * dA s) s, sub_self]
  have hcancel := sub_eq_zero.mp (hs_inj _ hexp)
  have hsplit : (((k + 1 : ℕ) : A) * dA s) • y₁ = ((k : A) * dA s) • y₁ + (dA s) • y₁ := by
    have hring : ((k + 1 : ℕ) : A) * dA s = (k : A) * dA s + dA s := by
      push_cast; ring
    rw [hring, add_smul]
  rw [hsplit, add_comm (((k : A) * dA s) • y₁) ((dA s) • y₁)] at hcancel
  exact add_left_cancel hcancel

/-- **Complete First-Jet Pole Removal for Horizontal Vectors
(`X-positive.tex` Lemma `lem:positive-lattice`)**:
under the hypotheses of `horizontal_first_jet_pole_step_descent`, for every pole order `m ∈ ℕ`,
every vector `y ∈ L` representing a horizontal fraction `y / s^m`
(`s • ∂L y = ((m : A) * ∂A s) • y`) satisfies `y = s^m • y₀` for an unlocalized horizontal lattice
element `y₀ ∈ L` with `∂L y₀ = 0`. -/
theorem horizontal_first_jet_pole_complete_removal
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (dA : A →+ A) (dL : L →+ L)
    (hLeibniz : ∀ (a : A) (y : L), dL (a • y) = (dA a) • y + a • dL y)
    {s : A}
    (hs_inj : ∀ y : L, s • y = 0 → y = 0)
    (hds_reg : ∀ y : L, (∃ z : L, (dA s) • y = s • z) → (∃ w : L, y = s • w))
    (hchar0_mod : ∀ (m : ℕ) (y : L), 1 ≤ m →
      (∃ z : L, (m : A) • y = s • z) → (∃ w : L, y = s • w))
    (m : ℕ) :
    ∀ {y : L}, s • dL y = ((m : A) * dA s) • y →
      ∃ y₀ : L, y = (s ^ m) • y₀ ∧ dL y₀ = 0 := by
  induction m with
  | zero =>
    intro y hhor
    simp only [Nat.cast_zero, zero_mul, zero_smul] at hhor
    exact ⟨y, by simp, hs_inj (dL y) hhor⟩
  | succ k ih =>
    intro y hhor
    obtain ⟨y₁, rfl, hhor₁⟩ :=
      horizontal_first_jet_pole_step_descent dA dL hLeibniz hs_inj hds_reg hchar0_mod hhor
    obtain ⟨y₀, rfl, hy₀⟩ := ih hhor₁
    refine ⟨y₀, ?_, hy₀⟩
    rw [← mul_smul, pow_succ']

/-- **Good vs. Positive Lattice Quantum-Degree Exclusion (`X-positive.tex` Lemma 10.3)**:
if every unlocalized homogeneous lattice element `y₀ ≠ 0` has quantum degree `q(y₀) ≥ qMin`
(`qMin = 0` for good modules, `qMin = 1` for positive modules such as bar length `s ≥ 1`), while
dividing by `s^m` shifts quantum degree to `q(y) - m · deg_q(s)`, any horizontal fraction `y / s^m`
(`y = s^m • y₀`, `∂L y₀ = 0`) with `y₀ ≠ 0` has true quantum degree `q(y₀) ≥ qMin` (hence no
nonzero horizontal vector exists in `q < 0` for good modules or in `q ≤ 0` for positive modules). -/
theorem no_horizontal_lattice_fraction_below_qMin
    {L : Type*} [AddCommGroup L]
    (qDeg : L → ℤ) (qMin : ℤ)
    (hlattice_q : ∀ y₀ : L, y₀ ≠ 0 → qMin ≤ qDeg y₀)
    {y₀ : L} {qTarget : ℤ} (hq_eq : y₀ ≠ 0 → qTarget = qDeg y₀)
    (hlt : qTarget < qMin) :
    y₀ = 0 := by
  by_contra hne
  have hge := hlattice_q y₀ hne
  have heq := hq_eq hne
  omega

end HorizontalFirstJetPoleRemoval

/-! ## Section 3: Cable-Profile `2^m` Horizontal Kernel Splitting and DVR Good Reduction -/

section CableProfileHorizontalKernel

/-- In any commutative ring `B` with `(2 : B) * half = 1` and an additive derivation `∂ : B →+ B`
(`∂(x y) = (∂ x) y + x (∂ y)`), `∂ 1 = 0`, `∂ (-1) = 0`, `∂ half = 0`, and **every involution
`u ∈ B` (`u² = 1`) is horizontal (`∂ u = 0`)** (`X-positive.tex` Theorem `thm:positive-profiles`). -/
theorem derivation_eq_zero_of_involution {B : Type*} [CommRing B]
    (dOp : B →+ B) (hLeib : ∀ x y : B, dOp (x * y) = dOp x * y + x * dOp y)
    {half u : B} (h2 : (2 : B) * half = 1) (hu : u ^ 2 = 1) :
    dOp 1 = 0 ∧ dOp half = 0 ∧ dOp u = 0 := by
  have hd1 : dOp 1 = 0 := by
    have h := hLeib 1 1
    simp only [mul_one, one_mul] at h
    have h0 : dOp 1 + 0 = dOp 1 + dOp 1 := by rw [add_zero]; exact h
    exact add_left_cancel h0.symm
  have hd2 : dOp 2 = 0 := by
    have h2eq : (2 : B) = 1 + 1 := by norm_num
    rw [h2eq, map_add, hd1, add_zero]
  have hdhalf : dOp half = 0 := by
    have h := hLeib 2 half
    rw [h2, hd1, hd2, zero_mul, zero_add] at h
    calc
      dOp half = ((2 : B) * half) * dOp half := by rw [h2, one_mul]
      _ = half * ((2 : B) * dOp half) := by ring
      _ = 0 := by rw [← h, mul_zero]
  have hdu : dOp u = 0 := by
    have h := hLeib u u
    rw [← sq, hu, hd1] at h
    have h2u : (2 : B) * u * dOp u = 0 := by
      linear_combination -h
    calc
      dOp u = ((2 : B) * half) * u ^ 2 * dOp u := by rw [h2, hu, one_mul, one_mul]
      _ = half * u * ((2 : B) * u * dOp u) := by ring
      _ = 0 := by rw [h2u, mul_zero]
  exact ⟨hd1, hdhalf, hdu⟩

private theorem derivation_finset_prod_eq_zero {ι B : Type*} [CommRing B]
    (dOp : B →+ B) (hLeib : ∀ x y : B, dOp (x * y) = dOp x * y + x * dOp y)
    (hd1 : dOp 1 = 0) (s : Finset ι) (f : ι → B)
    (hf : ∀ i ∈ s, dOp (f i) = 0) :
    dOp (∏ i ∈ s, f i) = 0 := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _
    simpa using hd1
  · intro a t hat ih hft
    rw [Finset.prod_insert hat, hLeib,
      hft a (Finset.mem_insert_self a t),
      ih (fun i hi => hft i (Finset.mem_insert_of_mem hi)),
      zero_mul, mul_zero, add_zero]

/-- Sign scalar `+1` or `-1` in `B` associated to a boolean sign choice. -/
def boolSign {B : Type*} [CommRing B] (b : Bool) : B :=
  if b then 1 else -1

@[simp]
theorem boolSign_sq {B : Type*} [CommRing B] (b : Bool) :
    (boolSign b : B) ^ 2 = 1 := by
  cases b <;> simp [boolSign]

/-- The `m`-fold cable sign-profile idempotent
`z_ε = ∏_{j=0}^{m-1} half · (1 + ε_j v_j)` (`ε ∈ Fin m → Bool ≃ {±1}^m`)
(`X-positive.tex` Theorem `thm:positive-profiles`, `X-close.tex` Proposition `sew:product`). -/
def signProfileIdempotent {B : Type*} [CommRing B] {m : ℕ}
    (half : B) (v : Fin m → B) (ε : Fin m → Bool) : B :=
  ∏ j : Fin m, (half * (1 + boolSign (ε j) * v j))

/-- **Complete Horizontal `2^m`-Idempotent Algebra of the Cable Profiles
(`X-positive.tex` Theorem `thm:positive-profiles`)**:
given `m` commuting cable-profile involutions `v : Fin m → B` (`(v j)² = 1`) in a commutative ring
`B` with `(2 : B) * half = 1` and derivation `∂`:
1. Every sign-profile idempotent `z_ε` is horizontal (`∂ z_ε = 0`),
2. `z_ε² = z_ε` for every `ε : Fin m → Bool`,
3. `z_{ε₁} · z_{ε₂} = 0` whenever `ε₁ ≠ ε₂`, and
4. `∑_{ε : Fin m → Bool} z_ε = 1`. -/
theorem signProfileIdempotent_complete_system {B : Type*} [CommRing B] {m : ℕ}
    (dOp : B →+ B) (hLeib : ∀ x y : B, dOp (x * y) = dOp x * y + x * dOp y)
    {half : B} (h2 : (2 : B) * half = 1)
    (v : Fin m → B) (hv : ∀ j : Fin m, (v j) ^ 2 = 1) :
    (∀ ε : Fin m → Bool, dOp (signProfileIdempotent half v ε) = 0) ∧
      (∀ ε : Fin m → Bool,
        (signProfileIdempotent half v ε) ^ 2 = signProfileIdempotent half v ε) ∧
      (∀ ε₁ ε₂ : Fin m → Bool, ε₁ ≠ ε₂ →
        signProfileIdempotent half v ε₁ * signProfileIdempotent half v ε₂ = 0) ∧
      (∑ ε : Fin m → Bool, signProfileIdempotent half v ε) = 1 := by
  have hd1_half := derivation_eq_zero_of_involution dOp hLeib h2 (by norm_num : (1 : B) ^ 2 = 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε
    unfold signProfileIdempotent
    refine derivation_finset_prod_eq_zero dOp hLeib hd1_half.1 Finset.univ _ (fun j _ => ?_)
    have hdv := (derivation_eq_zero_of_involution dOp hLeib h2 (hv j)).2.2
    have hds : dOp (boolSign (ε j) : B) = 0 := by
      cases hε : ε j
      · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, map_neg, hd1_half.1, neg_zero]
      · simp only [boolSign, ↓reduceIte, hd1_half.1]
    rw [hLeib, hd1_half.2.1, zero_mul, zero_add, map_add, hd1_half.1, zero_add, hLeib, hds, hdv,
      zero_mul, mul_zero, add_zero, mul_zero]
  · intro ε
    unfold signProfileIdempotent
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hs2 : (boolSign (ε j) : B) ^ 2 = 1 := boolSign_sq (ε j)
    have hvj := hv j
    linear_combination half ^ 2 * (boolSign (ε j) : B) ^ 2 * hvj + half ^ 2 * hs2 +
      half * (1 + boolSign (ε j) * v j) * h2
  · intro ε₁ ε₂ hne
    have hex : ∃ j₀ : Fin m, ε₁ j₀ ≠ ε₂ j₀ := Function.ne_iff.mp hne
    obtain ⟨j₀, hj₀⟩ := hex
    unfold signProfileIdempotent
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hvj := hv j₀
    cases h1 : ε₁ j₀ <;> cases h2b : ε₂ j₀
    · exact absurd (h1.trans h2b.symm) hj₀
    · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
      linear_combination -half ^ 2 * hvj
    · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination -half ^ 2 * hvj
    · exact absurd (h1.trans h2b.symm) hj₀
  · unfold signProfileIdempotent
    rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) => half * (1 + boolSign b * v j))]
    refine Finset.prod_eq_one (fun j _ => ?_)
    have hbool : (∑ b : Bool, half * (1 + boolSign b * v j)) = (2 : B) * half := by
      rw [Fintype.sum_bool]
      simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [hbool, h2]

/-- Coordinatewise connection `∂` on the length-zero bidegree-`(0, 0)` sign-profile decomposition
`((Fin m → Bool) → A₀₀)` (`f ↦ ∑_ε f(ε) z_ε`, where `∂ z_ε = 0`). -/
def profileCoordDerivation {k A₀₀ : Type*} [Field k] [CommRing A₀₀] [Algebra k A₀₀]
    (dA : A₀₀ →ₗ[k] A₀₀) (m : ℕ) :
    ((Fin m → Bool) → A₀₀) →ₗ[k] ((Fin m → Bool) → A₀₀) where
  toFun f ε := dA (f ε)
  map_add' f g := by ext ε; simp
  map_smul' c f := by ext ε; simp

/-- **Exact `2^m`-Dimensional Horizontal Kernel Isomorphism
(`X-positive.tex` Theorem `thm:positive-profiles`, `X-close.tex` Theorem `X:profile(2)`)**:
whenever the geometrically integral match ring `A₀₀` over `k` (`[Nontrivial A₀₀]`) has exact
constants `ker(dA) = algebraMap k A₀₀ '' univ` (`∀ a, dA a = 0 ↔ ∃ c : k, algebraMap k A₀₀ c = a`),
the horizontal kernel `ker(profileCoordDerivation dA m)` across `m` disjoint knot-bar spheres is
`k`-linearly isomorphic to `((Fin m → Bool) → k)` of dimension
`Fintype.card (Fin m → Bool) = 2 ^ m`. -/
def horizontalKernelSignEquiv {k A₀₀ : Type*} [Field k] [CommRing A₀₀] [Nontrivial A₀₀]
    [Algebra k A₀₀] (dA : A₀₀ →ₗ[k] A₀₀)
    (hconst : ∀ a : A₀₀, dA a = 0 ↔ ∃ c : k, algebraMap k A₀₀ c = a)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k] LinearMap.ker (profileCoordDerivation dA m) where
  toFun c :=
    ⟨fun ε => algebraMap k A₀₀ (c ε), by
      rw [LinearMap.mem_ker]
      ext ε
      exact (hconst (algebraMap k A₀₀ (c ε))).mpr ⟨c ε, rfl⟩⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext ε
    simp
  map_smul' r c := by
    apply Subtype.ext
    ext ε
    simp [Algebra.smul_def]
  invFun f ε :=
    Classical.choose ((hconst (f.1 ε)).mp (congrFun (LinearMap.mem_ker.mp f.2) ε))
  left_inv c := by
    ext ε
    apply (RingHom.injective (algebraMap k A₀₀))
    exact Classical.choose_spec
      ((hconst (algebraMap k A₀₀ (c ε))).mp ((hconst _).mpr ⟨c ε, rfl⟩))
  right_inv f := by
    apply Subtype.ext
    ext ε
    exact Classical.choose_spec
      ((hconst (f.1 ε)).mp (congrFun (LinearMap.mem_ker.mp f.2) ε))

/-- Coordinatewise `k`-linear differential/translation map `((Fin m → Bool) → A₀₀) →ₗ[k]
((Fin m → Bool) → Ω)` into an arbitrary `k`-module codomain `Ω` (such as the degree-`2` first-jet
space `A_{0, 2}` or cotangent/multi-derivation space `ι → A₀₀` of the arc algebra `A`, where the
arc-translation operator `∂|_{A_{0, 0}} : A_{0, 0} → A_{0, 2}` lands in `X-positive.tex`
Theorem `thm:positive-profiles`). -/
def profileCoordMap {k A₀₀ Ω : Type*} [CommRing k] [AddCommGroup A₀₀] [AddCommGroup Ω]
    [Module k A₀₀] [Module k Ω] (dA : A₀₀ →ₗ[k] Ω) (m : ℕ) :
    ((Fin m → Bool) → A₀₀) →ₗ[k] ((Fin m → Bool) → Ω) where
  toFun f ε := dA (f ε)
  map_add' f g := by ext ε; simp
  map_smul' c f := by ext ε; simp

/-- **Generalized `2^m`-Dimensional Horizontal Kernel Isomorphism for First-Jet / Multi-Derivation
Codomains (`X-positive.tex` Theorem `thm:positive-profiles`)**:
because the arc-translation operator `∂ : A_{0, 0} → A_{0, 2}` raises quantum degree by `2` and
tests the full first-jet differential (`dA : A₀₀ →ₗ[k] Ω`), whenever `ker(dA) = k`
(`∀ a : A₀₀, dA a = 0 ↔ ∃ c : k, algebraMap k A₀₀ c = a`), the horizontal kernel
`ker(profileCoordMap dA m)` is canonically `k`-linearly isomorphic to `((Fin m → Bool) → k)` of
dimension `2^m`, with no assumption that `Ω = A₀₀`. -/
def horizontalKernelMapSignEquiv {k A₀₀ Ω : Type*} [Field k] [CommRing A₀₀] [Nontrivial A₀₀]
    [Algebra k A₀₀] [AddCommGroup Ω] [Module k Ω] (dA : A₀₀ →ₗ[k] Ω)
    (hconst : ∀ a : A₀₀, dA a = 0 ↔ ∃ c : k, algebraMap k A₀₀ c = a)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k] LinearMap.ker (profileCoordMap dA m) where
  toFun c :=
    ⟨fun ε => algebraMap k A₀₀ (c ε), by
      rw [LinearMap.mem_ker]
      ext ε
      exact (hconst (algebraMap k A₀₀ (c ε))).mpr ⟨c ε, rfl⟩⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext ε
    simp
  map_smul' r c := by
    apply Subtype.ext
    ext ε
    simp [Algebra.smul_def]
  invFun f ε :=
    Classical.choose ((hconst (f.1 ε)).mp (congrFun (LinearMap.mem_ker.mp f.2) ε))
  left_inv c := by
    ext ε
    apply (RingHom.injective (algebraMap k A₀₀))
    exact Classical.choose_spec
      ((hconst (algebraMap k A₀₀ (c ε))).mp ((hconst _).mpr ⟨c ε, rfl⟩))
  right_inv f := by
    apply Subtype.ext
    ext ε
    exact Classical.choose_spec
      ((hconst (f.1 ε)).mp (congrFun (LinearMap.mem_ker.mp f.2) ε))

/-- Exact cardinality `|{±1}^m| = 2^m` of the `m`-sphere sign-profile index set `Fin m → Bool`
(`= 2` for a single knot-bar sphere `m = 1`). -/
theorem card_signProfiles_eq_two_pow (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Color-collision diagonal restriction `k^{\Omega^I} →ₗ[k] k^\Omega` (`F ↦ (ω ↦ F(fun _ => ω))`)
from `c` separated colors on `m` knot-bar spheres to the collided single-color profile space
(`X-close.tex` Proposition `sew:product` & Theorem `X:profile(3)`). -/
def collisionDiagonalRestrict (k : Type*) [CommRing k] (c m : ℕ) :
    ((Fin c → Fin m → Bool) → k) →ₗ[k] ((Fin m → Bool) → k) where
  toFun F ω := F (fun _ => ω)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Surjectivity and Vacuum Preservation of Color-Collision Profile Restriction**:
for `c ≥ 1` colors and `m` disjoint knot-bar spheres, `collisionDiagonalRestrict k c m` sends the
constant vacuum `1` to `1` and is surjective (admitting an explicit `k`-linear section reading
color `0`). -/
theorem collisionDiagonalRestrict_vacuum_and_surjective
    (k : Type*) [CommRing k] {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    collisionDiagonalRestrict k c m (fun _ => 1) = (fun _ => 1) ∧
      Function.Surjective (collisionDiagonalRestrict k c m) := by
  refine ⟨rfl, ?_⟩
  intro g
  let i₀ : Fin c := ⟨0, hc⟩
  refine ⟨fun Φ => g (Φ i₀), ?_⟩
  ext ω
  rfl

/-- **DVR Good-Reduction Uniformizer Torsion-Freeness and Residue Injection
(`X-close.tex` Corollary `cor:modular-integral`)**:
in the derived special-fiber cohomology sequence `0 → H0_V →[· π] H0_V →[q] H0_k` (where
`H^{-1}_δ(W_V^{\mathrm{fin}} ⊗_V k) = 0` makes multiplication by the uniformizer `π` injective on
`H0_V` and `ker q = im(· π)`):
1. Every uniformizer power `(· π)^[n]` (`n ∈ ℕ`) is injective on `H0_V` (zero `π^∞`-torsion), and
2. Two integral classes `x, y ∈ H0_V` have the same residue image `q x = q y` in `H0_k` if and
   only if `x - y ∈ im(· π)` (`H0_V / π H0_V ↪ H0_k`). -/
theorem dvr_good_reduction_torsionFree_and_mod_injective
    {H0V H0k : Type*} [AddCommGroup H0V] [AddCommGroup H0k]
    (mulPi : H0V →+ H0V) (resMap : H0V →+ H0k)
    (hpi_inj : Function.Injective mulPi)
    (hexact : ∀ z : H0V, resMap z = 0 ↔ ∃ w : H0V, mulPi w = z) :
    (∀ n : ℕ, Function.Injective (mulPi^[n])) ∧
      (∀ x y : H0V, resMap x = resMap y ↔ ∃ w : H0V, mulPi w = x - y) := by
  refine ⟨fun n => hpi_inj.iterate n, ?_⟩
  intro x y
  rw [← sub_eq_zero, ← map_sub]
  exact hexact (x - y)

end CableProfileHorizontalKernel

end TruthMines.SmoothPoincare4D

end
