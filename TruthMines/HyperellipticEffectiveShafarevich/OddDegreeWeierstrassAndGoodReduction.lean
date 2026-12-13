import Mathlib.FieldTheory.SplittingField.Construction
import TruthMines.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel

/-!
# Odd-Degree Weierstrass Hyperelliptic Curves, Lockhart Discriminants & Local Good Reduction

This module develops the algebraic and local-valuation foundations for hyperelliptic curves of
arbitrary genus `g ≥ 1` with a rational Weierstrass point over an algebraic number field `K`
(following Lockhart, *Trans. Amer. Math. Soc.* **342**, 1994, Definitions 1.2 & 1.6, and
von Känel, *J. Théor. Nombres Bordeaux* **26**, 2014, Section 2, pp. 509–511):

1. **Affine Polynomial Scaling & Exact Discriminant Transformation (`affineScalePoly`)**:
   For any monic separable polynomial `f ∈ K[X]` of degree `n ≥ 1`, `a ∈ Kˣ`, and `b ∈ K`, proves
   that `affineScalePoly f a b := a⁻ⁿ f(a X + b)` is monic separable of degree `n` with exact
   discriminant `(affineScalePoly f a b).discr = (a⁻¹) ^ (n * (n - 1)) * f.discr`.
2. **Odd-Degree Weierstrass Models (`OddHyperellipticCurve K g`) & Isomorphism Group
   (`OddHyperellipticChange K g`)**:
   Represents `Y² + Q(X) Y = P(X)` (`1 ≤ g`, `P` monic of degree `2g + 1`, `deg Q ≤ g`,
   `P + (1/4) Q²` separable) with Lockhart Weierstrass discriminant
   `W.Δ = 2^{4g} * (P + (1/4) Q²).discr`, establishes the `MulAction` of variable changes
   `(X, Y) = (u² X' + r, u^{2g+1} Y' + H(X'))` (`deg H ≤ g`), proves the exact scaling laws
   `(chg • W).completedPoly = affineScalePoly W.completedPoly (u²) r` and
   `(chg • W).Δ = (u⁻¹)^{4g(2g+1)} * W.Δ`, and constructs the explicit depressed scaling
   transformation sending any `W` to `Y'² = X'^{2g+1} + ∑_{k=2}^{2g+1} (ũ^{2k} c_k) X'^{2g+1-k}`.
3. **Local DVR Smooth Weierstrass Reduction (`HasGoodReductionAt`, `HasGoodReductionOutside`) &
   All-Genus Non-Vacuity (`artinSchreierHyperellipticCurve`)**:
   Formalizes local `𝓞_{K, v}`-integrality, global `𝓞_K`-integrality, `MulAction`-invariance of
   `HasGoodReductionAt`, and proves that for every genus `g ≥ 1` and every number field `K`,
   `Y² + Y = X^{2g+1}` has Lockhart discriminant `(-1)^g * (2g + 1)^{2g + 1}` and good reduction
   at every finite place `v ∤ (2g + 1)` (including all dyadic places `v ∣ 2`).
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.HyperellipticEffectiveShafarevich

/-! ## Section 1: Monic Affine Polynomial Scaling & Exact Discriminant Identity -/

private lemma multiset_map_prod_of_nodup {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨ha_not, ht_nodup⟩ := Multiset.nodup_cons.mp hs
    have ha_not_fin : a ∉ t.toFinset := by simpa using ha_not
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert ha_not_fin, ih ht_nodup]

private lemma splits_finset_prod_X_sub_C {L ι : Type*} [Field L]
    (s : Finset ι) (f : ι → L) :
    (∏ i ∈ s, (X - C (f i) : L[X])).Splits := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty]
    exact Polynomial.Splits.C 1
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C (f a)) ih

private lemma finset_prod_comp_poly {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∏ i ∈ s, f i).comp q = ∏ i ∈ s, (f i).comp q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Polynomial.mul_comp, Finset.prod_cons, ih]

private lemma finset_sum_comp_poly {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Polynomial.add_comp, Finset.sum_cons, ih]

/-- Monic affine-rescaled polynomial `a⁻ⁿ * f(a X + b)` for `f : F[X]` of degree `n = f.natDegree`. -/
noncomputable def affineScalePoly {F : Type*} [Field F] (f : F[X]) (a b : F) : F[X] :=
  C ((a⁻¹) ^ f.natDegree) * f.comp (C a * X + C b)

lemma natDegree_C_mul_X_add_C {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    (C a * X + C b : F[X]).natDegree = 1 := by
  compute_degree!

lemma leadingCoeff_C_mul_X_add_C {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    (C a * X + C b : F[X]).leadingCoeff = a := by
  have hdeg : (C a * X + C b : F[X]).natDegree = 1 := natDegree_C_mul_X_add_C ha b
  rw [Polynomial.leadingCoeff, hdeg]
  simp

lemma affineScalePoly_natDegree {F : Type*} [Field F] (f : F[X])
    {a : F} (ha : a ≠ 0) (b : F) :
    (affineScalePoly f a b).natDegree = f.natDegree := by
  unfold affineScalePoly
  have hlin_deg : (C a * X + C b : F[X]).natDegree = 1 := natDegree_C_mul_X_add_C ha b
  have hcomp_deg : (f.comp (C a * X + C b)).natDegree = f.natDegree := by
    rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hc_ne : (a⁻¹) ^ f.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero ha)
  rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]

lemma affineScalePoly_monic {F : Type*} [Field F] {f : F[X]} (hmon : f.Monic)
    {a : F} (ha : a ≠ 0) (b : F) :
    (affineScalePoly f a b).Monic := by
  unfold affineScalePoly
  have hlin_deg : (C a * X + C b : F[X]).natDegree ≠ 0 := by
    rw [natDegree_C_mul_X_add_C ha b]; exact one_ne_zero
  have hlc_comp : (f.comp (C a * X + C b)).leadingCoeff = a ^ f.natDegree := by
    rw [Polynomial.leadingCoeff_comp hlin_deg, hmon.leadingCoeff, one_mul,
      leadingCoeff_C_mul_X_add_C ha b]
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_comp,
    ← mul_pow, inv_mul_cancel₀ ha, one_pow]

lemma affineScalePoly_map {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (f : F[X]) (a b : F) :
    (affineScalePoly f a b).map φ = affineScalePoly (f.map φ) (φ a) (φ b) := by
  unfold affineScalePoly
  have hdeg : (f.map φ).natDegree = f.natDegree := f.natDegree_map_eq_of_injective φ.injective
  rw [hdeg, Polynomial.map_mul, Polynomial.map_C, map_pow, map_inv₀, Polynomial.map_comp]
  simp

lemma affineScalePoly_comp_mul {F : Type*} [Field F] (f : F[X])
    {a₁ a₂ : F} (_ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b₁ b₂ : F) :
    affineScalePoly (affineScalePoly f a₂ b₂) a₁ b₁ =
      affineScalePoly f (a₂ * a₁) (a₂ * b₁ + b₂) := by
  have hdeg₂ : (affineScalePoly f a₂ b₂).natDegree = f.natDegree :=
    affineScalePoly_natDegree f ha₂ b₂
  change C ((a₁⁻¹) ^ (affineScalePoly f a₂ b₂).natDegree) *
      (affineScalePoly f a₂ b₂).comp (C a₁ * X + C b₁) =
    C (((a₂ * a₁)⁻¹) ^ f.natDegree) * f.comp (C (a₂ * a₁) * X + C (a₂ * b₁ + b₂))
  rw [hdeg₂]
  unfold affineScalePoly
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have hlin :
      (C a₂ * X + C b₂ : F[X]).comp (C a₁ * X + C b₁) =
        C (a₂ * a₁) * X + C (a₂ * b₁ + b₂) := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]
  rw [hlin, ← mul_assoc, ← Polynomial.C_mul, mul_inv_rev, mul_pow, mul_comm (a₁⁻¹ ^ f.natDegree)]

lemma affineScalePoly_one_zero {F : Type*} [Field F] (f : F[X]) :
    affineScalePoly f 1 0 = f := by
  unfold affineScalePoly
  simp

/-- Factorization of `(affineScalePoly f a b).map φ` into linear factors over any field `L`
splitting a monic separable `f`. -/
lemma affineScalePoly_map_eq_prod_roots {F L : Type*} [Field F] [Field L] [Algebra F L]
    {f : F[X]} (hmon : f.Monic) (hsep : f.Separable)
    (hsp : (f.map (algebraMap F L)).Splits)
    {a : F} (ha : a ≠ 0) (b : F) :
    let φ := algebraMap F L
    let R := (f.map φ).roots.toFinset
    (affineScalePoly f a b).map φ =
      ∏ α ∈ R, (X - C (φ a⁻¹ * (α - φ b))) := by
  intro φ R
  have hmon_L : (f.map φ).Monic := hmon.map φ
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_L : (f.map φ).natDegree = f.natDegree := f.natDegree_map_eq_of_injective φ.injective
  have hcard_R : R.card = f.natDegree := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hfL_prod : f.map φ = ∏ α ∈ R, (X - C α) := by
    have h1 := hsp.eq_prod_roots_of_monic hmon_L
    rw [multiset_map_prod_of_nodup hnodup] at h1
    exact h1
  have haL : φ a ≠ 0 := (map_ne_zero φ).mpr ha
  rw [affineScalePoly_map]
  change C (((φ a)⁻¹) ^ (f.map φ).natDegree) * (f.map φ).comp (C (φ a) * X + C (φ b)) = _
  rw [hdeg_L, hfL_prod, finset_prod_comp_poly]
  have hfactor :
      (∏ α ∈ R, (X - C α : L[X]).comp (C (φ a) * X + C (φ b))) =
        C ((φ a) ^ f.natDegree) * ∏ α ∈ R, (X - C (φ a⁻¹ * (α - φ b))) := by
    have hterm :
        ∀ α ∈ R,
          (X - C α : L[X]).comp (C (φ a) * X + C (φ b)) =
            C (φ a) * (X - C (φ a⁻¹ * (α - φ b))) := by
      intro α _
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [mul_sub, ← Polynomial.C_mul, map_inv₀, mul_inv_cancel_left₀ haL, Polynomial.C_sub]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      ← Polynomial.C_pow]
  rw [hfactor, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow, inv_mul_cancel₀ haL,
    one_pow, Polynomial.C_1, one_mul]

lemma affineScalePoly_separable {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hsep : f.Separable) {a : F} (ha : a ≠ 0) (b : F) :
    (affineScalePoly f a b).Separable := by
  let L := f.SplittingField
  let φ := algebraMap F L
  let R : Finset L := (f.map φ).roots.toFinset
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  rw [← Polynomial.separable_map φ]
  rw [affineScalePoly_map_eq_prod_roots hmon hsep hsp ha b]
  let g : L → L := fun α => φ a⁻¹ * (α - φ b)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have haL : φ a⁻¹ ≠ 0 := (map_ne_zero φ).mpr (inv_ne_zero ha)
    exact sub_left_injective (mul_left_cancel₀ haL hxy)
  have himg : (∏ β ∈ R.image g, (X - C β : L[X])) = ∏ α ∈ R, (X - C (g α)) :=
    Finset.prod_image (fun x _ y _ h => hg_inj h)
  change (∏ α ∈ R, (X - C (g α) : L[X])).Separable
  rw [← himg]
  exact Polynomial.separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)

/-- **Exact Discriminant Scaling Law for Monic Separable Polynomials**:
For any monic separable `f : F[X]` of degree `n ≥ 1`, any `a ≠ 0`, and any `b : F`,
`(affineScalePoly f a b).discr = (a⁻¹) ^ (n * (n - 1)) * f.discr`. -/
theorem affineScalePoly_discr {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hsep : f.Separable) (hdeg1 : 1 ≤ f.natDegree)
    {a : F} (ha : a ≠ 0) (b : F) :
    (affineScalePoly f a b).discr =
      (a⁻¹) ^ (f.natDegree * (f.natDegree - 1)) * f.discr := by
  let L := f.SplittingField
  let φ := algebraMap F L
  let n := f.natDegree
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset L := (f.map φ).roots.toFinset
  have hdeg_L : (f.map φ).natDegree = n := f.natDegree_map_eq_of_injective φ.injective
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  let f' := affineScalePoly f a b
  have hmon' : f'.Monic := affineScalePoly_monic hmon ha b
  have hsep' : f'.Separable := affineScalePoly_separable hmon hsep ha b
  have hdeg' : f'.natDegree = n := affineScalePoly_natDegree f ha b
  have hdeg1' : 1 ≤ f'.natDegree := by omega
  let g : L → L := fun α => φ a⁻¹ * (α - φ b)
  have haL_inv : φ a⁻¹ ≠ 0 := (map_ne_zero φ).mpr (inv_ne_zero ha)
  have hg_inj : Function.Injective g := fun x y hxy =>
    sub_left_injective (mul_left_cancel₀ haL_inv hxy)
  have hf'_prod : f'.map φ = ∏ β ∈ R.image g, (X - C β) := by
    rw [Finset.prod_image (fun x _ y _ h => hg_inj h)]
    exact affineScalePoly_map_eq_prod_roots hmon hsep hsp ha b
  have hsp' : (f'.map φ).Splits := by
    rw [hf'_prod]
    exact splits_finset_prod_X_sub_C (R.image g) id
  have hroots'_eq : (f'.map φ).roots.toFinset = R.image g := by
    ext β
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hmon'.map φ).ne_zero, Polynomial.IsRoot,
      hf'_prod]
    have hev : (∏ x ∈ R.image g, (X - C x : L[X])).eval β = ∏ x ∈ R.image g, (β - x) := by
      change Polynomial.evalRingHom β (∏ x ∈ R.image g, (X - C x : L[X])) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun x _ => ?_
      change (X - C x : L[X]).eval β = β - x
      simp
    rw [hev, Finset.prod_eq_zero_iff]
    simp only [sub_eq_zero]
    exact ⟨fun ⟨γ, hγ, hβγ⟩ => hβγ ▸ hγ, fun hβ => ⟨β, hβ, rfl⟩⟩
  have hprod1 := prod_root_diffs_eq_sign_mul_discr hmon hsep hdeg1 hsp
  have hprod2 := prod_root_diffs_eq_sign_mul_discr hmon' hsep' hdeg1' hsp'
  dsimp only at hprod1 hprod2
  rw [hdeg', hroots'_eq] at hprod2
  have himg_prod :
      (∏ β₁ ∈ R.image g, ∏ β₂ ∈ (R.image g).erase β₁, (β₁ - β₂)) =
        (φ a⁻¹) ^ (n * (n - 1)) * ∏ α₁ ∈ R, ∏ α₂ ∈ R.erase α₁, (α₁ - α₂) := by
    rw [Finset.prod_image (fun x _ y _ h => hg_inj h)]
    have hinner :
        ∀ α₁ ∈ R,
          (∏ β₂ ∈ (R.image g).erase (g α₁), (g α₁ - β₂)) =
            (φ a⁻¹) ^ (n - 1) * ∏ α₂ ∈ R.erase α₁, (α₁ - α₂) := by
      intro α₁ hα₁
      have her : (R.image g).erase (g α₁) = (R.erase α₁).image g := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, x, hx, rfl⟩
          exact ⟨x, ⟨fun h => hne (h ▸ rfl), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
          exact ⟨fun h => hne (hg_inj h), x, hx, rfl⟩
      rw [her, Finset.prod_image (fun x _ y _ h => hg_inj h)]
      have hsub : ∀ α₂ ∈ R.erase α₁, g α₁ - g α₂ = φ a⁻¹ * (α₁ - α₂) := fun α₂ _ => by
        dsimp only [g]; ring
      rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hα₁, hcard_R]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      ← pow_mul, Nat.mul_comm (n - 1) n]
  rw [himg_prod, hprod1] at hprod2
  have hsign_ne : (-1 : L) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply φ.injective
  apply mul_left_cancel₀ hsign_ne
  rw [← hprod2, map_mul, map_pow, map_inv₀]
  ring

/-- Pure translation `f.comp (X + C τ)` preserves `discr` identically for monic separable `f`. -/
theorem comp_X_add_C_discr {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hsep : f.Separable) (hdeg1 : 1 ≤ f.natDegree) (τ : F) :
    (f.comp (X + C τ)).discr = f.discr := by
  have heq : affineScalePoly f 1 τ = f.comp (X + C τ) := by
    unfold affineScalePoly; simp
  have hd := affineScalePoly_discr hmon hsep hdeg1 one_ne_zero τ
  rwa [heq, inv_one, one_pow, one_mul] at hd

/-! ## Section 2: Odd-Degree Weierstrass Hyperelliptic Curves & Variable-Change Group Action -/

/-- Odd-degree Weierstrass hyperelliptic curve `Y² + Q(X) Y = P(X)` of genus `g ≥ 1` over `K`
(a hyperelliptic curve of genus `g` with a `K`-rational Weierstrass point placed at `∞`), following
Lockhart (*Trans. Amer. Math. Soc.* **342**, 1994, Def. 1.2) and von Känel (*J. Théor. Nombres
Bordeaux* **26**, 2014, Section 2). -/
structure OddHyperellipticCurve (K : Type*) [Field K] (g : ℕ) where
  hg : 1 ≤ g
  P : K[X]
  Q : K[X]
  monic_P : P.Monic
  natDegree_P : P.natDegree = 2 * g + 1
  natDegree_Q_le : Q.natDegree ≤ g
  separable_completed : (P + C (1 / 4 : K) * Q ^ 2).Separable

@[ext]
lemma OddHyperellipticCurve.ext {K : Type*} [Field K] {g : ℕ}
    {W₁ W₂ : OddHyperellipticCurve K g} (hP : W₁.P = W₂.P) (hQ : W₁.Q = W₂.Q) :
    W₁ = W₂ := by
  cases W₁; cases W₂; cases hP; cases hQ; rfl

namespace OddHyperellipticCurve

section Algebraic

variable {K : Type*} [Field K] {g : ℕ}

/-- Completed monic degree-`(2g + 1)` polynomial `P(X) + (1/4) Q(X)²` obtained by completing the
square `(Y + Q(X)/2)² = P(X) + (1/4) Q(X)²`. -/
def completedPoly (W : OddHyperellipticCurve K g) : K[X] :=
  W.P + C (1 / 4 : K) * W.Q ^ 2

lemma natDegree_quarter_Q_sq_lt (W : OddHyperellipticCurve K g) :
    (C (1 / 4 : K) * W.Q ^ 2).natDegree < W.P.natDegree := by
  rw [W.natDegree_P]
  have h1 : (C (1 / 4 : K) * W.Q ^ 2).natDegree ≤ (W.Q ^ 2).natDegree :=
    Polynomial.natDegree_C_mul_le _ _
  have h2 : (W.Q ^ 2).natDegree ≤ 2 * W.Q.natDegree := Polynomial.natDegree_pow_le
  have h3 := W.natDegree_Q_le
  omega

lemma completedPoly_natDegree (W : OddHyperellipticCurve K g) :
    W.completedPoly.natDegree = 2 * g + 1 := by
  unfold completedPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt W.natDegree_quarter_Q_sq_lt, W.natDegree_P]

lemma completedPoly_monic (W : OddHyperellipticCurve K g) :
    W.completedPoly.Monic :=
  W.monic_P.add_of_left (Polynomial.degree_lt_degree W.natDegree_quarter_Q_sq_lt)

lemma completedPoly_separable (W : OddHyperellipticCurve K g) :
    W.completedPoly.Separable :=
  W.separable_completed

lemma completedPoly_discr_ne_zero (W : OddHyperellipticCurve K g) :
    W.completedPoly.discr ≠ 0 := by
  let L := W.completedPoly.SplittingField
  let φ := algebraMap K L
  have hsp : (W.completedPoly.map φ).Splits := Polynomial.SplittingField.splits _
  have hdeg1 : 1 ≤ W.completedPoly.natDegree := by rw [W.completedPoly_natDegree]; omega
  have hprod := prod_root_diffs_eq_sign_mul_discr
    W.completedPoly_monic W.completedPoly_separable hdeg1 hsp
  dsimp only at hprod
  intro h0
  rw [h0, map_zero, mul_zero] at hprod
  rcases Finset.prod_eq_zero_iff.mp hprod with ⟨α, _, hinner0⟩
  rcases Finset.prod_eq_zero_iff.mp hinner0 with ⟨β, hβ_er, hsub0⟩
  exact (Finset.mem_erase.mp hβ_er).1 (sub_eq_zero.mp hsub0).symm

/-- Lockhart–von Känel Weierstrass discriminant `Δ(W) = 2^{4g} * discr(P + Q²/4)`
(Lockhart, *Trans. Amer. Math. Soc.* **342**, 1994, Def. 1.6; von Känel, 2014, Section 2, p. 510;
coinciding with `WeierstrassCurve.Δ` for `g = 1`). -/
def Δ (W : OddHyperellipticCurve K g) : K :=
  (2 : K) ^ (4 * g) * W.completedPoly.discr

lemma Δ_ne_zero [CharZero K] (W : OddHyperellipticCurve K g) : W.Δ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_ne_zero) W.completedPoly_discr_ne_zero

/-- Predicate that `W` is in depressed short Weierstrass normal form `Y² = P(X)` with `Q = 0` and
zero subleading coefficient `P.coeff (2 * g) = 0`. -/
def IsDepressed (W : OddHyperellipticCurve K g) : Prop :=
  W.Q = 0 ∧ W.P.coeff (2 * g) = 0

end Algebraic

end OddHyperellipticCurve

/-- Admissible Weierstrass variable change `(X, Y) = (u² X' + r, u^{2g+1} Y' + H(X'))` (`u ∈ Kˣ`,
`r ∈ K`, `H ∈ K[X]` with `H.natDegree ≤ g`) preserving the odd-degree Weierstrass shape and the
marked Weierstrass point at `∞` (Lockhart 1994, Def. 1.5; von Känel 2014, Section 2, p. 510). -/
structure OddHyperellipticChange (K : Type*) [Field K] (g : ℕ) where
  u : Kˣ
  r : K
  H : K[X]
  natDegree_H_le : H.natDegree ≤ g

@[ext]
lemma OddHyperellipticChange.ext {K : Type*} [Field K] {g : ℕ}
    {c₁ c₂ : OddHyperellipticChange K g}
    (hu : c₁.u = c₂.u) (hr : c₁.r = c₂.r) (hH : c₁.H = c₂.H) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hu; cases hr; cases hH; rfl

namespace OddHyperellipticChange

section GroupOps

variable {K : Type*} [Field K] {g : ℕ}

private lemma comp_lin_natDegree_le {F : K[X]} {m : ℕ} (hF : F.natDegree ≤ m) (a b : K) :
    (F.comp (C a * X + C b)).natDegree ≤ m := by
  calc
    (F.comp (C a * X + C b)).natDegree
      ≤ F.natDegree * (C a * X + C b).natDegree := Polynomial.natDegree_comp_le
    _ ≤ m * 1 := Nat.mul_le_mul hF (by compute_degree!)
    _ = m := Nat.mul_one m

private lemma comp_linear_comp_linear (a₂ b₂ a₁ b₁ : K) :
    (C a₂ * X + C b₂ : K[X]).comp (C a₁ * X + C b₁) =
      C (a₂ * a₁) * X + C (a₂ * b₁ + b₂) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]

instance : One (OddHyperellipticChange K g) where
  one := ⟨1, 0, 0, by simp⟩

instance : Mul (OddHyperellipticChange K g) where
  mul c₁ c₂ :=
    { u := c₁.u * c₂.u
      r := ((c₂.u : K) ^ 2) * c₁.r + c₂.r
      H := C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H +
        c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r)
      natDegree_H_le := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans c₁.natDegree_H_le
        · exact comp_lin_natDegree_le c₂.natDegree_H_le _ _ }

instance : Inv (OddHyperellipticChange K g) where
  inv c :=
    { u := c.u⁻¹
      r := -(((c.u : K)⁻¹ ^ 2) * c.r)
      H := -(C ((c.u : K)⁻¹ ^ (2 * g + 1)) *
        c.H.comp (C ((c.u : K)⁻¹ ^ 2) * X + C (-(((c.u : K)⁻¹ ^ 2) * c.r))))
      natDegree_H_le := by
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (comp_lin_natDegree_le c.natDegree_H_le _ _) }

@[simp] lemma one_u : (1 : OddHyperellipticChange K g).u = 1 := rfl
@[simp] lemma one_r : (1 : OddHyperellipticChange K g).r = 0 := rfl
@[simp] lemma one_H : (1 : OddHyperellipticChange K g).H = 0 := rfl

@[simp] lemma mul_u (c₁ c₂ : OddHyperellipticChange K g) : (c₁ * c₂).u = c₁.u * c₂.u := rfl
@[simp] lemma mul_r (c₁ c₂ : OddHyperellipticChange K g) :
    (c₁ * c₂).r = ((c₂.u : K) ^ 2) * c₁.r + c₂.r := rfl
@[simp] lemma mul_H (c₁ c₂ : OddHyperellipticChange K g) :
    (c₁ * c₂).H =
      C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H +
        c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r) := rfl

@[simp] lemma inv_u (c : OddHyperellipticChange K g) : c⁻¹.u = c.u⁻¹ := rfl
@[simp] lemma inv_r (c : OddHyperellipticChange K g) :
    c⁻¹.r = -(((c.u : K)⁻¹ ^ 2) * c.r) := rfl
@[simp] lemma inv_H (c : OddHyperellipticChange K g) :
    c⁻¹.H =
      -(C ((c.u : K)⁻¹ ^ (2 * g + 1)) *
        c.H.comp (C ((c.u : K)⁻¹ ^ 2) * X + C (-(((c.u : K)⁻¹ ^ 2) * c.r)))) := rfl

instance : Group (OddHyperellipticChange K g) where
  mul_assoc c₁ c₂ c₃ := by
    ext1
    · exact mul_assoc _ _ _
    · simp only [mul_r, mul_u, Units.val_mul]
      ring
    · simp only [mul_H, mul_u, mul_r, Units.val_mul]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
        comp_linear_comp_linear]
      have hmul_sq : ((c₂.u : K) ^ 2) * ((c₁.u : K) ^ 2) = ((c₁.u : K) * (c₂.u : K)) ^ 2 := by ring
      have hmul_odd :
          C (((c₂.u : K) * (c₃.u : K)) ^ (2 * g + 1)) * c₁.H =
            C ((c₃.u : K) ^ (2 * g + 1)) * (C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H) := by
        rw [← mul_assoc, ← Polynomial.C_mul, ← mul_pow, mul_comm (c₃.u : K)]
      rw [hmul_sq, hmul_odd, mul_add, add_assoc]
  one_mul c := by
    ext1
    · exact one_mul _
    · simp
    · simp
  mul_one c := by
    ext1
    · exact mul_one _
    · simp
    · simp
  inv_mul_cancel c := by
    have hu : (c.u : K) * (c.u : K)⁻¹ = 1 := mul_inv_cancel₀ c.u.ne_zero
    ext1
    · exact inv_mul_cancel _
    · simp only [mul_r, inv_r]
      calc
        ((c.u : K) ^ 2) * (-(((c.u : K)⁻¹ ^ 2) * c.r)) + c.r
          = -(((c.u : K) * (c.u : K)⁻¹) ^ 2 * c.r) + c.r := by ring
        _ = 0 := by rw [hu]; ring
    · simp only [mul_H, inv_H, inv_u, inv_r, Units.val_inv_eq_inv_val]
      have hpow : C ((c.u : K) ^ (2 * g + 1)) * C ((c.u : K)⁻¹ ^ (2 * g + 1)) = (1 : K[X]) := by
        rw [← Polynomial.C_mul, ← mul_pow, hu, one_pow, Polynomial.C_1]
      set G := c.H.comp (C ((c.u : K)⁻¹ ^ 2) * X + C (-(((c.u : K)⁻¹ ^ 2) * c.r)))
      calc
        C ((c.u : K) ^ (2 * g + 1)) * (-(C ((c.u : K)⁻¹ ^ (2 * g + 1)) * G)) + G
          = -((C ((c.u : K) ^ (2 * g + 1)) * C ((c.u : K)⁻¹ ^ (2 * g + 1))) * G) + G := by ring
        _ = 0 := by rw [hpow, one_mul, neg_add_cancel]

/-- Transformed linear coefficient `Q'` of `chg • W`. -/
def smulQ (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) : K[X] :=
  C ((chg.u : K)⁻¹ ^ (2 * g + 1)) *
    (C 2 * chg.H + W.Q.comp (C ((chg.u : K) ^ 2) * X + C chg.r))

/-- Transformed RHS polynomial `P'` of `chg • W`. -/
def smulP (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) : K[X] :=
  C ((chg.u : K)⁻¹ ^ (2 * (2 * g + 1))) *
    (W.P.comp (C ((chg.u : K) ^ 2) * X + C chg.r) - chg.H ^ 2 -
      W.Q.comp (C ((chg.u : K) ^ 2) * X + C chg.r) * chg.H)

lemma smulQ_natDegree_le (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    (chg.smulQ W).natDegree ≤ g := by
  unfold smulQ
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans chg.natDegree_H_le
  · exact comp_lin_natDegree_le W.natDegree_Q_le _ _

end GroupOps

section Action

variable {K : Type*} [Field K] [CharZero K] {g : ℕ}

lemma smulP_add_quarter_smulQ_sq (chg : OddHyperellipticChange K g)
    (W : OddHyperellipticCurve K g) :
    chg.smulP W + C (1 / 4 : K) * (chg.smulQ W) ^ 2 =
      affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r := by
  unfold smulP smulQ affineScalePoly
  rw [W.completedPoly_natDegree]
  unfold OddHyperellipticCurve.completedPoly
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
  have hu_pow :
      (((chg.u : K) ^ 2)⁻¹) ^ (2 * g + 1) = (chg.u : K)⁻¹ ^ (2 * (2 * g + 1)) := by
    rw [← inv_pow, ← pow_mul]
  have hquarter : (C (1 / 4 : K) : K[X]) * C (4 : K) = 1 := by
    rw [← Polynomial.C_mul]; norm_num
  have hsq :
      (chg.u : K)⁻¹ ^ (2 * g + 1) * (chg.u : K)⁻¹ ^ (2 * g + 1) =
        (chg.u : K)⁻¹ ^ (2 * (2 * g + 1)) := by
    rw [← pow_add, ← two_mul]
  rw [hu_pow]
  set P_c := W.P.comp (C ((chg.u : K) ^ 2) * X + C chg.r)
  set Q_c := W.Q.comp (C ((chg.u : K) ^ 2) * X + C chg.r)
  set U := C ((chg.u : K)⁻¹ ^ (2 * (2 * g + 1)))
  have hU2 : (C ((chg.u : K)⁻¹ ^ (2 * g + 1)) : K[X]) ^ 2 = U := by
    rw [sq, ← Polynomial.C_mul, hsq]
  have hC2_sq : (C (2 : K) : K[X]) ^ 2 = C (4 : K) := by
    rw [sq, ← Polynomial.C_mul]; norm_num
  have hC2_2 : (2 : K[X]) * C (2 : K) = C (4 : K) := by
    have h2 : (2 : K[X]) = C (2 : K) := by norm_cast
    rw [h2, ← Polynomial.C_mul]; norm_num
  calc
    U * (P_c - chg.H ^ 2 - Q_c * chg.H) +
        C (1 / 4 : K) * (C ((chg.u : K)⁻¹ ^ (2 * g + 1)) * (C 2 * chg.H + Q_c)) ^ 2
      = U * (P_c - chg.H ^ 2 - Q_c * chg.H) +
          U * (C (1 / 4 : K) * ((C 2) ^ 2 * chg.H ^ 2 + (2 * C 2) * chg.H * Q_c + Q_c ^ 2)) := by
        rw [mul_pow, hU2]
        ring
    _ = U * (P_c - chg.H ^ 2 - Q_c * chg.H) +
          U * ((C (1 / 4 : K) * C (4 : K)) * chg.H ^ 2 +
            (C (1 / 4 : K) * C (4 : K)) * chg.H * Q_c + C (1 / 4 : K) * Q_c ^ 2) := by
        rw [hC2_sq, hC2_2]; ring
    _ = U * (P_c + C (1 / 4 : K) * Q_c ^ 2) := by
        rw [hquarter]; ring

/-- Action of `OddHyperellipticChange K g` on `OddHyperellipticCurve K g`. -/
def smulCurve (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    OddHyperellipticCurve K g :=
  have hu2_ne : ((chg.u : K) ^ 2) ≠ 0 := pow_ne_zero 2 chg.u.ne_zero
  have haff_monic : (affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r).Monic :=
    affineScalePoly_monic W.completedPoly_monic hu2_ne chg.r
  have haff_deg :
      (affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r).natDegree = 2 * g + 1 := by
    rw [affineScalePoly_natDegree W.completedPoly hu2_ne chg.r, W.completedPoly_natDegree]
  have hP_eq :
      chg.smulP W =
        affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r +
          (-(C (1 / 4 : K) * (chg.smulQ W) ^ 2)) := by
    linear_combination chg.smulP_add_quarter_smulQ_sq W
  have hQ_sq_lt :
      (-(C (1 / 4 : K) * (chg.smulQ W) ^ 2)).natDegree <
        (affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r).natDegree := by
    rw [Polynomial.natDegree_neg, haff_deg]
    have h1 := Polynomial.natDegree_C_mul_le (1 / 4 : K) ((chg.smulQ W) ^ 2)
    have h2 : ((chg.smulQ W) ^ 2).natDegree ≤ 2 * (chg.smulQ W).natDegree :=
      Polynomial.natDegree_pow_le
    have h3 := chg.smulQ_natDegree_le W
    omega
  { hg := W.hg
    P := chg.smulP W
    Q := chg.smulQ W
    monic_P := by
      rw [hP_eq]
      exact haff_monic.add_of_left (Polynomial.degree_lt_degree hQ_sq_lt)
    natDegree_P := by
      rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hQ_sq_lt, haff_deg]
    natDegree_Q_le := chg.smulQ_natDegree_le W
    separable_completed := by
      rw [chg.smulP_add_quarter_smulQ_sq W]
      exact affineScalePoly_separable W.completedPoly_monic W.completedPoly_separable hu2_ne chg.r }

instance : SMul (OddHyperellipticChange K g) (OddHyperellipticCurve K g) :=
  ⟨smulCurve⟩

@[simp]
lemma smul_P (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    (chg • W).P = chg.smulP W := rfl

@[simp]
lemma smul_Q (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    (chg • W).Q = chg.smulQ W := rfl

@[simp]
lemma smul_completedPoly (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    (chg • W).completedPoly = affineScalePoly W.completedPoly ((chg.u : K) ^ 2) chg.r :=
  chg.smulP_add_quarter_smulQ_sq W

instance : MulAction (OddHyperellipticChange K g) (OddHyperellipticCurve K g) where
  one_smul W := by
    ext1
    · simp [smulP]
    · simp [smulQ]
  mul_smul c₁ c₂ W := by
    have hQ : (c₁ * c₂).smulQ W = c₁.smulQ (c₂ • W) := by
      simp only [smulQ, smul_Q, mul_u, mul_r, mul_H, Units.val_mul, mul_inv_rev]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.comp_assoc, comp_linear_comp_linear]
      have hmul_sq : ((c₂.u : K) ^ 2) * ((c₁.u : K) ^ 2) = ((c₁.u : K) * (c₂.u : K)) ^ 2 := by ring
      rw [hmul_sq]
      have hu2 : (c₂.u : K)⁻¹ * (c₂.u : K) = 1 := inv_mul_cancel₀ c₂.u.ne_zero
      have hcancel :
          (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) * ((c₂.u : K) ^ (2 * g + 1)) =
            (c₁.u : K)⁻¹ ^ (2 * g + 1) := by
        calc
          (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) * ((c₂.u : K) ^ (2 * g + 1))
            = ((c₂.u : K)⁻¹ * (c₂.u : K)) ^ (2 * g + 1) * (c₁.u : K)⁻¹ ^ (2 * g + 1) := by ring
          _ = (c₁.u : K)⁻¹ ^ (2 * g + 1) := by rw [hu2, one_pow, one_mul]
      have hterm1 :
          C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) *
              (C 2 * (C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H)) =
            C ((c₁.u : K)⁻¹ ^ (2 * g + 1)) * (C 2 * c₁.H) := by
        simp only [← mul_assoc, ← Polynomial.C_mul]
        congr 2
        linear_combination 2 * hcancel
      have hterm2 :
          C ((c₁.u : K)⁻¹ ^ (2 * g + 1)) *
              (C ((c₂.u : K)⁻¹ ^ (2 * g + 1)) *
                (C 2 * c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r) +
                  W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ 2) * X +
                    C (((c₂.u : K) ^ 2) * c₁.r + c₂.r)))) =
            C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) *
              (C 2 * c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r) +
                W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ 2) * X +
                  C (((c₂.u : K) ^ 2) * c₁.r + c₂.r))) := by
        rw [← mul_assoc, ← Polynomial.C_mul, ← mul_pow, mul_comm ((c₁.u : K)⁻¹)]
      calc
        C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) *
            (C 2 * (C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H +
              c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r)) +
              W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ 2) * X +
                C (((c₂.u : K) ^ 2) * c₁.r + c₂.r)))
          = C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) *
              (C 2 * (C ((c₂.u : K) ^ (2 * g + 1)) * c₁.H)) +
            C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ (2 * g + 1)) *
              (C 2 * c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r) +
                W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ 2) * X +
                  C (((c₂.u : K) ^ 2) * c₁.r + c₂.r))) := by ring
        _ = C ((c₁.u : K)⁻¹ ^ (2 * g + 1)) *
              (C 2 * c₁.H +
                C ((c₂.u : K)⁻¹ ^ (2 * g + 1)) *
                  (C 2 * c₂.H.comp (C ((c₁.u : K) ^ 2) * X + C c₁.r) +
                    W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ 2) * X +
                      C (((c₂.u : K) ^ 2) * c₁.r + c₂.r)))) := by
            rw [hterm1, ← hterm2]; ring
    have hcomp :
        ((c₁ * c₂) • W).completedPoly = (c₁ • (c₂ • W)).completedPoly := by
      rw [smul_completedPoly, smul_completedPoly, smul_completedPoly,
        affineScalePoly_comp_mul W.completedPoly
          (pow_ne_zero 2 c₁.u.ne_zero) (pow_ne_zero 2 c₂.u.ne_zero)]
      simp only [mul_u, mul_r, Units.val_mul]
      congr 2; ring
    ext1
    · have h1 :
          ((c₁ * c₂) • W).P =
            ((c₁ * c₂) • W).completedPoly - C (1 / 4 : K) * ((c₁ * c₂) • W).Q ^ 2 := by
        unfold OddHyperellipticCurve.completedPoly; ring
      have h2 :
          (c₁ • (c₂ • W)).P =
            (c₁ • (c₂ • W)).completedPoly - C (1 / 4 : K) * (c₁ • (c₂ • W)).Q ^ 2 := by
        unfold OddHyperellipticCurve.completedPoly; ring
      rw [h1, h2, hcomp, smul_Q, smul_Q, hQ]
    · simpa only [smul_Q] using hQ

@[simp]
lemma smul_Δ (chg : OddHyperellipticChange K g) (W : OddHyperellipticCurve K g) :
    (chg • W).Δ = ((chg.u : K)⁻¹ ^ (4 * g * (2 * g + 1))) * W.Δ := by
  unfold OddHyperellipticCurve.Δ
  rw [smul_completedPoly,
    affineScalePoly_discr W.completedPoly_monic W.completedPoly_separable
      (by rw [W.completedPoly_natDegree]; omega) (pow_ne_zero 2 chg.u.ne_zero) chg.r,
    W.completedPoly_natDegree]
  have hpow :
      (((chg.u : K) ^ 2)⁻¹) ^ ((2 * g + 1) * (2 * g + 1 - 1)) =
        (chg.u : K)⁻¹ ^ (4 * g * (2 * g + 1)) := by
    have hsub : 2 * g + 1 - 1 = 2 * g := by omega
    have hexp : 2 * ((2 * g + 1) * (2 * g)) = 4 * g * (2 * g + 1) := by ring
    rw [hsub, ← inv_pow, ← pow_mul, hexp]
  rw [hpow]
  ring

/-- Trace center `r₀ = - (W.completedPoly.coeff (2 * g)) / (2 * g + 1)` of `W.completedPoly`. -/
def traceCenter (W : OddHyperellipticCurve K g) : K :=
  -(W.completedPoly.coeff (2 * g)) / ((2 * g + 1 : ℕ) : K)

/-- Depressed monic polynomial `f₁(X) = W.completedPoly.comp (X + C r₀)` with `f₁.coeff (2g) = 0`
and `f₁.discr = W.completedPoly.discr`. -/
def depressedCompletedPoly (W : OddHyperellipticCurve K g) : K[X] :=
  W.completedPoly.comp (X + C (traceCenter W))

omit [CharZero K] in
lemma depressedCompletedPoly_eq_affineScale (W : OddHyperellipticCurve K g) :
    depressedCompletedPoly W = affineScalePoly W.completedPoly 1 (traceCenter W) := by
  unfold depressedCompletedPoly affineScalePoly
  simp

omit [CharZero K] in
lemma depressedCompletedPoly_monic (W : OddHyperellipticCurve K g) :
    (depressedCompletedPoly W).Monic := by
  rw [depressedCompletedPoly_eq_affineScale]
  exact affineScalePoly_monic W.completedPoly_monic one_ne_zero _

omit [CharZero K] in
lemma depressedCompletedPoly_natDegree (W : OddHyperellipticCurve K g) :
    (depressedCompletedPoly W).natDegree = 2 * g + 1 := by
  rw [depressedCompletedPoly_eq_affineScale,
    affineScalePoly_natDegree W.completedPoly one_ne_zero,
    W.completedPoly_natDegree]

omit [CharZero K] in
lemma depressedCompletedPoly_separable (W : OddHyperellipticCurve K g) :
    (depressedCompletedPoly W).Separable := by
  rw [depressedCompletedPoly_eq_affineScale]
  exact affineScalePoly_separable W.completedPoly_monic W.completedPoly_separable one_ne_zero _

omit [CharZero K] in
lemma depressedCompletedPoly_discr (W : OddHyperellipticCurve K g) :
    (depressedCompletedPoly W).discr = W.completedPoly.discr :=
  comp_X_add_C_discr W.completedPoly_monic W.completedPoly_separable
    (by rw [W.completedPoly_natDegree]; omega) _

lemma depressedCompletedPoly_coeff_two_mul_g (W : OddHyperellipticCurve K g) :
    (depressedCompletedPoly W).coeff (2 * g) = 0 := by
  unfold depressedCompletedPoly
  let n : ℕ := 2 * g + 1
  have hdeg : W.completedPoly.natDegree = n := W.completedPoly_natDegree
  have hlead : W.completedPoly.coeff n = 1 := by
    rw [← hdeg]; exact W.completedPoly_monic.leadingCoeff
  have hexpand :
      W.completedPoly = ∑ i ∈ Finset.range (n + 1), C (W.completedPoly.coeff i) * X ^ i := by
    rw [← hdeg]
    exact Polynomial.as_sum_range_C_mul_X_pow W.completedPoly
  conv_lhs => rw [hexpand]
  rw [finset_sum_comp_poly, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ i ∈ Finset.range (n + 1),
        ((C (W.completedPoly.coeff i) * X ^ i : K[X]).comp (X + C (traceCenter W))).coeff (2 * g) =
          W.completedPoly.coeff i * ((X + C (traceCenter W) : K[X]) ^ i).coeff (2 * g) := by
    intro i _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
  rw [Finset.sum_congr rfl hterm]
  have hvanish :
      ∀ i ∈ Finset.range (n + 1),
        i ≠ 2 * g → i ≠ n →
          W.completedPoly.coeff i * ((X + C (traceCenter W) : K[X]) ^ i).coeff (2 * g) = 0 := by
    intro i hi hne1 hne2
    have hlt : i < 2 * g := by
      have := Finset.mem_range.mp hi
      omega
    have hdeg_pow : ((X + C (traceCenter W) : K[X]) ^ i).natDegree ≤ i := by
      calc
        ((X + C (traceCenter W) : K[X]) ^ i).natDegree
          ≤ i * (X + C (traceCenter W) : K[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ i * 1 := Nat.mul_le_mul_left i (by compute_degree!)
        _ = i := Nat.mul_one i
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_pow.trans_lt hlt), mul_zero]
  have hne_gn : 2 * g ≠ n := by omega
  have hsub_pair : ({2 * g, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub_pair (fun i hi hnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hvanish i hi hnot.1 hnot.2)]
  rw [Finset.sum_pair hne_gn, hlead, one_mul]
  have hmon1 : (X + C (traceCenter W) : K[X]).Monic := Polynomial.monic_X_add_C (traceCenter W)
  have hdeg1 : (X + C (traceCenter W) : K[X]).natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hpow_mon : ((X + C (traceCenter W) : K[X]) ^ (2 * g)).coeff (2 * g) = 1 := by
    have hm := hmon1.pow (2 * g)
    have hd : ((X + C (traceCenter W) : K[X]) ^ (2 * g)).natDegree = 2 * g := by
      rw [Polynomial.natDegree_pow, hdeg1, mul_one]
    have hlc :
        ((X + C (traceCenter W) : K[X]) ^ (2 * g)).coeff
          (((X + C (traceCenter W) : K[X]) ^ (2 * g)).natDegree) = 1 :=
      hm.leadingCoeff
    rwa [hd] at hlc
  have hpow_sub :
      ((X + C (traceCenter W) : K[X]) ^ n).coeff (2 * g) = ((n : ℕ) : K) * traceCenter W := by
    rw [(Commute.all (X : K[X]) (C (traceCenter W))).add_pow n, Polynomial.finsetSum_coeff]
    have hmem : 2 * g ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (2 * g)]
    · rw [Polynomial.coeff_mul_natCast, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
        Polynomial.coeff_X_pow]
      simp only [↓reduceIte, one_mul]
      have hsub1 : n - 2 * g = 1 := by omega
      have hchoose : n.choose (2 * g) = n := by
        rw [← Nat.choose_symm (by omega : 2 * g ≤ n), hsub1, Nat.choose_one_right]
      rw [hsub1, pow_one, hchoose]
      ring
    · intro j _ hj_ne
      rw [Polynomial.coeff_mul_natCast, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
        Polynomial.coeff_X_pow]
      simp [Ne.symm hj_ne]
    · intro hnot; exact (hnot hmem).elim
  rw [hpow_mon, mul_one, hpow_sub]
  unfold traceCenter
  have hn_ne : ((2 * g + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [n]
  field_simp [hn_ne]
  ring

/-- Explicit variable change sending `W` to the depressed curve `Y'² = P'(X')` (`Q' = 0`,
`P'.coeff (2g) = 0`) with `P'(X') = affineScalePoly (depressedCompletedPoly W) (ũ⁻²) 0`, so
`P'.coeff (2g + 1 - k) = ũ^{2k} * (depressedCompletedPoly W).coeff (2g + 1 - k)` for `ũ ≠ 0`. -/
def toDepressedScale (W : OddHyperellipticCurve K g) {u_tilde : K} (hu : u_tilde ≠ 0) :
    OddHyperellipticChange K g :=
  let u_unit : Kˣ := Units.mk0 (u_tilde⁻¹) (inv_ne_zero hu)
  { u := u_unit
    r := traceCenter W
    H := -(C (1 / 2 : K) * W.Q.comp (C ((u_unit : K) ^ 2) * X + C (traceCenter W)))
    natDegree_H_le := by
      rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (comp_lin_natDegree_le W.natDegree_Q_le _ _) }

lemma toDepressedScale_smul_Q (W : OddHyperellipticCurve K g) {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).Q = 0 := by
  rw [smul_Q]
  unfold toDepressedScale smulQ
  simp only
  have h2_half : (C (2 : K) : K[X]) * C (1 / 2 : K) = 1 := by
    rw [← Polynomial.C_mul]; norm_num
  set Q_c := W.Q.comp (C (((Units.mk0 (u_tilde⁻¹) (inv_ne_zero hu) : Kˣ) : K) ^ 2) * X +
    C (traceCenter W))
  have hcancel : C (2 : K) * (-(C (1 / 2 : K) * Q_c)) + Q_c = 0 := by
    calc
      C (2 : K) * (-(C (1 / 2 : K) * Q_c)) + Q_c
        = -((C (2 : K) * C (1 / 2 : K)) * Q_c) + Q_c := by ring
      _ = 0 := by rw [h2_half, one_mul, neg_add_cancel]
  rw [hcancel, mul_zero]

lemma toDepressedScale_smul_P (W : OddHyperellipticCurve K g) {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).P =
      affineScalePoly (depressedCompletedPoly W) ((u_tilde⁻¹) ^ 2) 0 := by
  have hcomp := smul_completedPoly (toDepressedScale W hu) W
  have hP_eq : ((toDepressedScale W hu) • W).completedPoly = ((toDepressedScale W hu) • W).P := by
    unfold OddHyperellipticCurve.completedPoly
    rw [toDepressedScale_smul_Q W hu, sq, zero_mul, mul_zero, add_zero]
  rw [hP_eq] at hcomp
  rw [hcomp, depressedCompletedPoly_eq_affineScale,
    affineScalePoly_comp_mul W.completedPoly
      (pow_ne_zero 2 (inv_ne_zero hu)) one_ne_zero]
  simp [toDepressedScale]

lemma toDepressedScale_coeff_P (W : OddHyperellipticCurve K g) {u_tilde : K} (hu : u_tilde ≠ 0)
    (i : ℕ) (hi : i ≤ 2 * g + 1) :
    ((toDepressedScale W hu) • W).P.coeff i =
      u_tilde ^ (2 * (2 * g + 1 - i)) * (depressedCompletedPoly W).coeff i := by
  rw [toDepressedScale_smul_P W hu]
  unfold affineScalePoly
  rw [depressedCompletedPoly_natDegree, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul]
  have hcomp_coeff :
      ∀ F : K[X], ∀ a : K, (F.comp (C a * X)).coeff i = F.coeff i * a ^ i := by
    intro F a
    induction F using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmi : m = i
      · subst hmi; simp
      · simp [hmi, Ne.symm hmi]
  rw [hcomp_coeff]
  have hinv_inv : ((u_tilde⁻¹) ^ 2)⁻¹ = u_tilde ^ 2 := by rw [inv_pow, inv_inv]
  rw [hinv_inv, ← pow_mul, ← pow_mul, mul_comm ((depressedCompletedPoly W).coeff i), ← mul_assoc]
  congr 1
  have h2i : 2 * i ≤ 2 * (2 * g + 1) := Nat.mul_le_mul_left 2 hi
  have hsub : 2 * (2 * g + 1) - 2 * i = 2 * (2 * g + 1 - i) := by omega
  rw [← hsub]
  have hsplit : u_tilde ^ (2 * (2 * g + 1)) =
      u_tilde ^ (2 * (2 * g + 1) - 2 * i) * u_tilde ^ (2 * i) := by
    rw [← pow_add, Nat.sub_add_cancel h2i]
  rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]

lemma toDepressedScale_isDepressed (W : OddHyperellipticCurve K g)
    {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).IsDepressed := by
  refine ⟨toDepressedScale_smul_Q W hu, ?_⟩
  rw [toDepressedScale_coeff_P W hu (2 * g) (by omega),
    depressedCompletedPoly_coeff_two_mul_g W, mul_zero]

end Action

end OddHyperellipticChange

/-! ## Section 3: Local & Global Integrality, Good Reduction & All-Genus Non-Vacuity Witness -/

namespace OddHyperellipticCurve

section NumberField

variable {K : Type*} [Field K] [NumberField K] {g : ℕ}

/-- Local `𝓞_{K, v}`-integrality of the Weierstrass equation `Y² + Q(X) Y = P(X)` at a finite place
`v : FinitePlace K` (`v (P.coeff i) ≤ 1` and `v (Q.coeff i) ≤ 1` for all `i`, equivalently all
coefficients lift to `localRingAtPlace v`). -/
def IsLocalIntegral (W : OddHyperellipticCurve K g) (v : FinitePlace K) : Prop :=
  (∀ i : ℕ, v (W.P.coeff i) ≤ 1) ∧ (∀ i : ℕ, v (W.Q.coeff i) ≤ 1)

/-- Global `𝓞 K`-integrality of the Weierstrass equation `Y² + Q(X) Y = P(X)`: all coefficients of
`W.P` and `W.Q` lie in `𝓞 K`. -/
def IsGlobalIntegral (W : OddHyperellipticCurve K g) : Prop :=
  (∀ i : ℕ, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = W.P.coeff i) ∧
    (∀ i : ℕ, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = W.Q.coeff i)

lemma IsGlobalIntegral.isLocalIntegral {W : OddHyperellipticCurve K g}
    (hW : W.IsGlobalIntegral) (v : FinitePlace K) :
    W.IsLocalIntegral v := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := hW.1 i
    rw [← ha, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  · obtain ⟨b, hb⟩ := hW.2 i
    rw [← hb, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal b

/-- Local smooth Weierstrass reduction at `v : FinitePlace K` (von Känel, *J. Théor. Nombres
Bordeaux* **26**, 2014, Section 2, p. 510): `W` admits an isomorphic local `𝓞_{K, v}`-integral
Weierstrass equation `chg • W` whose Lockhart discriminant `(chg • W).Δ` is a `v`-adic unit
(`v (chg • W).Δ = 1`). -/
def HasGoodReductionAt (W : OddHyperellipticCurve K g) (v : FinitePlace K) : Prop :=
  ∃ chg : OddHyperellipticChange K g, (chg • W).IsLocalIntegral v ∧ v (chg • W).Δ = 1

/-- `W` has good reduction outside `S : Finset (FinitePlace K)` if `W.HasGoodReductionAt v` holds at
every finite place `v ∉ S`. -/
def HasGoodReductionOutside (W : OddHyperellipticCurve K g) (S : Finset (FinitePlace K)) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → W.HasGoodReductionAt v

@[simp]
lemma hasGoodReductionAt_smul_iff (chg : OddHyperellipticChange K g)
    (W : OddHyperellipticCurve K g) (v : FinitePlace K) :
    (chg • W).HasGoodReductionAt v ↔ W.HasGoodReductionAt v := by
  constructor
  · rintro ⟨c, hint, hΔ⟩
    exact ⟨c * chg, by simpa [mul_smul] using hint, by simpa [mul_smul] using hΔ⟩
  · rintro ⟨c, hint, hΔ⟩
    refine ⟨c * chg⁻¹, ?_, ?_⟩
    · simpa [mul_smul, inv_smul_smul] using hint
    · simpa [mul_smul, inv_smul_smul] using hΔ

@[simp]
lemma hasGoodReductionOutside_smul_iff (chg : OddHyperellipticChange K g)
    (W : OddHyperellipticCurve K g) (S : Finset (FinitePlace K)) :
    (chg • W).HasGoodReductionOutside S ↔ W.HasGoodReductionOutside S := by
  simp [HasGoodReductionOutside]

/-- At any non-dyadic finite place `v` (`v (2 : K) = 1`) where `W` has a local integral smooth
Weierstrass model `W_v = chg • W`, the completed polynomial `W_v.completedPoly` has `v`-integral
coefficients (`∀ i, v (W_v.completedPoly.coeff i) ≤ 1`) and `v`-unit discriminant
(`v W_v.completedPoly.discr = 1`). -/
lemma exists_local_completedPoly_unit_discr_of_hasGoodReductionAt
    {W : OddHyperellipticCurve K g} {v : FinitePlace K}
    (hgood : W.HasGoodReductionAt v) (hv2 : v (2 : K) = 1) :
    ∃ chg : OddHyperellipticChange K g,
      (∀ i : ℕ, v ((chg • W).completedPoly.coeff i) ≤ 1) ∧
        v (chg • W).completedPoly.discr = 1 := by
  obtain ⟨chg, ⟨hP, hQ⟩, hΔ⟩ := hgood
  refine ⟨chg, fun i => ?_, ?_⟩
  · unfold completedPoly
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hv4 : v (1 / 4 : K) = 1 := by
      have h4 : (1 / 4 : K) = ((2 : K) ^ 2)⁻¹ := by norm_num
      rw [h4, map_inv₀, map_pow, hv2, one_pow, inv_one]
    have hQ2 : ∀ j : ℕ, v (((chg • W).Q ^ 2).coeff j) ≤ 1 := by
      intro j
      rw [sq, Polynomial.coeff_mul]
      have hsum :
          ∀ p ∈ Finset.antidiagonal j,
            v (((chg • W).Q.coeff p.1) * ((chg • W).Q.coeff p.2)) ≤ 1 := by
        intro p _
        rw [map_mul]
        exact (mul_le_mul (hQ p.1) (hQ p.2) (apply_nonneg v _) zero_le_one).trans (by norm_num)
      have hfin_le :
          ∀ S : Finset (ℕ × ℕ),
            (∀ p ∈ S, v (((chg • W).Q.coeff p.1) * ((chg • W).Q.coeff p.2)) ≤ 1) →
              v (∑ p ∈ S, ((chg • W).Q.coeff p.1) * ((chg • W).Q.coeff p.2)) ≤ 1 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp
        | cons a T ha ih =>
          intro hST
          rw [Finset.sum_cons]
          exact (FinitePlace.add_le v _ _).trans
            (max_le (hST a (Finset.mem_cons_self a T))
              (ih fun b hb => hST b (Finset.mem_cons_of_mem hb)))
      exact hfin_le (Finset.antidiagonal j) hsum
    refine (FinitePlace.add_le v _ _).trans (max_le (hP i) ?_)
    rw [map_mul, hv4, one_mul]
    exact hQ2 i
  · unfold Δ at hΔ
    rw [map_mul, map_pow, hv2, one_pow, one_mul] at hΔ
    exact hΔ

end NumberField

end OddHyperellipticCurve

/-! ### Explicit All-Genus Non-Vacuity Witness `Y² + Y = X^{2g + 1}` (`1 ≤ g`) -/

/-- Separability of `X ^ n + C c` over any field `F` of characteristic zero whenever `1 ≤ n` and
`c ≠ 0`. -/
lemma separable_X_pow_add_C {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {c : F} (hc : c ≠ 0) :
    (X ^ n + C c : F[X]).Separable := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨C (c⁻¹), -(C (c⁻¹ * (n : F)⁻¹) * X), ?_⟩
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_X_pow]
  have hpow : X * X ^ (n - 1) = (X : F[X]) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have h1 : C (c⁻¹) * C c = (1 : F[X]) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have h2 : C (c⁻¹ * (n : F)⁻¹) * C (n : F) = C (c⁻¹) := by
    rw [← Polynomial.C_mul, mul_assoc, inv_mul_cancel₀ hnF, mul_one]
  calc
    C (c⁻¹) * (X ^ n + C c) + -(C (c⁻¹ * (n : F)⁻¹) * X) * (C (n : F) * X ^ (n - 1))
      = C (c⁻¹) * X ^ n + C (c⁻¹) * C c -
          (C (c⁻¹ * (n : F)⁻¹) * C (n : F)) * (X * X ^ (n - 1)) := by ring
    _ = 1 := by rw [h1, h2, hpow]; ring

/-- Exact discriminant of `X ^ (2g + 1) + C c` (`c ≠ 0`):
`(X ^ (2g + 1) + C c).discr = (-1)^g * (2g + 1)^{2g + 1} * c^{2g}`. -/
lemma discr_X_pow_odd_add_C {F : Type*} [Field F] [CharZero F]
    (g : ℕ) {c : F} (hc : c ≠ 0) :
    (X ^ (2 * g + 1) + C c : F[X]).discr =
      (-1 : F) ^ g * ((2 * g + 1 : ℕ) : F) ^ (2 * g + 1) * c ^ (2 * g) := by
  let n : ℕ := 2 * g + 1
  let f : F[X] := X ^ n + C c
  have hn1 : 1 ≤ n := by omega
  have hmon : f.Monic := by
    dsimp only [f]
    exact (Polynomial.monic_X_pow n).add_of_left
      (by rw [Polynomial.degree_C hc, Polynomial.degree_X_pow]; exact_mod_cast (show 0 < n by omega))
  have hdeg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hsep : f.Separable := separable_X_pow_add_C hn1 hc
  let L := f.SplittingField
  let φ := algebraMap F L
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset L := (f.map φ).roots.toFinset
  have hdeg_L : (f.map φ).natDegree = n := by
    rw [f.natDegree_map_eq_of_injective φ.injective, hdeg]
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hfL_prod : f.map φ = ∏ α ∈ R, (X - C α) := by
    have h1 := hsp.eq_prod_roots_of_monic (hmon.map φ)
    rw [multiset_map_prod_of_nodup hnodup] at h1
    exact h1
  have hprod_roots : ∏ α ∈ R, α = -φ c := by
    have hev0 := congrArg (Polynomial.eval 0) hfL_prod
    have hlhs : (f.map φ).eval 0 = φ c := by
      dsimp only [f]
      simp [show n ≠ 0 by omega]
    have hrhs : (∏ α ∈ R, (X - C α : L[X])).eval 0 = ∏ α ∈ R, (-α) := by
      change Polynomial.evalRingHom (0 : L) (∏ α ∈ R, (X - C α : L[X])) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun α _ => ?_
      change (X - C α : L[X]).eval 0 = -α
      simp
    rw [hlhs, hrhs] at hev0
    have hneg : (∏ α ∈ R, (-α)) = (-1 : L) ^ n * ∏ α ∈ R, α := by
      have h1 : ∀ α ∈ R, (-α : L) = (-1 : L) * α := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_R]
    have hodd : (-1 : L) ^ n = -1 := by
      dsimp only [n]; rw [pow_add, pow_mul]; norm_num
    rw [hneg, hodd] at hev0
    linear_combination hev0
  have hprod_deriv :
      (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
        ((n : ℕ) : L) ^ n * (φ c) ^ (2 * g) := by
    have hmon_L : (f.map φ).Monic := hmon.map φ
    have h1 :
        (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) = ∏ α ∈ R, (f.map φ).derivative.eval α := by
      refine Finset.prod_congr rfl fun α hα => ?_
      have hα_mem : α ∈ (f.map φ).roots := Multiset.mem_toFinset.mp hα
      rw [hsp.eval_root_derivative hmon_L hα_mem]
      have hmap_nodup : ((f.map φ).roots.erase α).Nodup := hnodup.erase α
      have her_eq : ((f.map φ).roots.erase α).toFinset = R.erase α := by
        ext x
        rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
        exact hnodup.mem_erase_iff
      rw [multiset_map_prod_of_nodup hmap_nodup, her_eq]
    have hf_deriv : f.derivative = C ((n : ℕ) : F) * X ^ (2 * g) := by
      dsimp only [f]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_X_pow]
      have hsub : n - 1 = 2 * g := by omega
      rw [hsub]
    have hderiv : (f.map φ).derivative = C ((n : ℕ) : L) * X ^ (2 * g) := by
      rw [Polynomial.derivative_map, hf_deriv, Polynomial.map_mul, Polynomial.map_C,
        map_natCast, Polynomial.map_pow, Polynomial.map_X]
    rw [h1, hderiv]
    have hev : ∀ α ∈ R, (C ((n : ℕ) : L) * X ^ (2 * g) : L[X]).eval α =
        ((n : ℕ) : L) * α ^ (2 * g) := fun α _ => by simp
    have hpow_prod : (∏ α ∈ R, α ^ (2 * g)) = (∏ α ∈ R, α) ^ (2 * g) :=
      Finset.prod_pow R (2 * g) (fun α : L => α)
    rw [Finset.prod_congr rfl hev, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      hpow_prod, hprod_roots, pow_mul (-φ c) 2 g, neg_sq, ← pow_mul]
  have hdiscr_prod := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg]; exact hn1) hsp
  dsimp only at hdiscr_prod
  rw [hdeg, hprod_deriv] at hdiscr_prod
  have hsign : (-1 : L) ^ (n * (n - 1) / 2) = (-1 : L) ^ g := by
    have hdiv : n * (n - 1) / 2 = (2 * g + 1) * g := by
      have hsub : n - 1 = 2 * g := by omega
      have hmul : n * (2 * g) = 2 * (n * g) := by ring
      rw [hsub, hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    have hexp : (2 * g + 1) * g = 2 * (g * g) + g := by ring
    rw [hdiv, hexp, pow_add, pow_mul]
    norm_num
  rw [hsign] at hdiscr_prod
  apply φ.injective
  have hsign_sq : (-1 : L) ^ g * (-1 : L) ^ g = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, map_pow]
  calc
    φ f.discr
      = (-1 : L) ^ g * ((-1 : L) ^ g * φ f.discr) := by
          rw [← mul_assoc, hsign_sq, one_mul]
    _ = (-1 : L) ^ g * ((n : ℕ) : L) ^ n * φ c ^ (2 * g) := by
          rw [← hdiscr_prod]; ring

/-- Canonical all-genus curve `Y² + Y = X^{2g + 1}` (`1 ≤ g`), globally `𝓞 K`-integral with good
reduction at all finite places `v ∤ (2g + 1)` (including all dyadic places `v ∣ 2`). -/
def artinSchreierHyperellipticCurve (K : Type*) [Field K] [CharZero K]
    (g : ℕ) (hg : 1 ≤ g) : OddHyperellipticCurve K g where
  hg := hg
  P := X ^ (2 * g + 1)
  Q := 1
  monic_P := Polynomial.monic_X_pow _
  natDegree_P := Polynomial.natDegree_X_pow _
  natDegree_Q_le := by rw [Polynomial.natDegree_one]; omega
  separable_completed := by
    have hrw : (X ^ (2 * g + 1) + C (1 / 4 : K) * (1 : K[X]) ^ 2) =
        X ^ (2 * g + 1) + C (1 / 4 : K) := by simp
    rw [hrw]
    exact separable_X_pow_add_C (by omega) (by norm_num)

lemma artinSchreierHyperellipticCurve_Δ {K : Type*} [Field K] [CharZero K]
    (g : ℕ) (hg : 1 ≤ g) :
    (artinSchreierHyperellipticCurve K g hg).Δ =
      (-1 : K) ^ g * ((2 * g + 1 : ℕ) : K) ^ (2 * g + 1) := by
  unfold OddHyperellipticCurve.Δ OddHyperellipticCurve.completedPoly
    artinSchreierHyperellipticCurve
  simp only [one_pow, mul_one]
  rw [discr_X_pow_odd_add_C g (by norm_num : (1 / 4 : K) ≠ 0)]
  have hcancel : (2 : K) ^ (4 * g) * (1 / 4 : K) ^ (2 * g) = 1 := by
    have h4 : (4 : ℕ) * g = 2 * (2 * g) := by ring
    rw [h4, pow_mul, ← mul_pow]
    norm_num
  calc
    (2 : K) ^ (4 * g) *
        ((-1 : K) ^ g * ((2 * g + 1 : ℕ) : K) ^ (2 * g + 1) * (1 / 4 : K) ^ (2 * g))
      = ((-1 : K) ^ g * ((2 * g + 1 : ℕ) : K) ^ (2 * g + 1)) *
          ((2 : K) ^ (4 * g) * (1 / 4 : K) ^ (2 * g)) := by ring
    _ = (-1 : K) ^ g * ((2 * g + 1 : ℕ) : K) ^ (2 * g + 1) := by rw [hcancel, mul_one]

/-- **All-Genus Non-Vacuity Theorem**:
For every genus `g ≥ 1` and every algebraic number field `K`, `artinSchreierHyperellipticCurve K g hg`
(`Y² + Y = X^{2g + 1}`) is globally `𝓞 K`-integral and satisfies `HasGoodReductionOutside` for the
finite set of places dividing `2g + 1` (in particular having good reduction at every `v ∣ 2`). -/
theorem artinSchreierHyperellipticCurve_hasGoodReductionOutside
    (K : Type*) [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g) :
    let hn_ne : ((2 * g + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    (artinSchreierHyperellipticCurve K g hg).IsGlobalIntegral ∧
      (artinSchreierHyperellipticCurve K g hg).HasGoodReductionOutside
        (sUnitSupport ((2 * g + 1 : ℕ) : K) hn_ne) := by
  intro hn_ne
  have hglob : (artinSchreierHyperellipticCurve K g hg).IsGlobalIntegral := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only [artinSchreierHyperellipticCurve]
      rw [Polynomial.coeff_X_pow]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    · dsimp only [artinSchreierHyperellipticCurve]
      rw [Polynomial.coeff_one]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
  refine ⟨hglob, fun v hv => ⟨1, ?_, ?_⟩⟩
  · rw [one_smul]
    exact hglob.isLocalIntegral v
  · rw [one_smul, artinSchreierHyperellipticCurve_Δ, map_mul, map_pow, map_neg_eq_map, map_one,
      one_pow, one_mul, map_pow]
    have hv_n : v ((2 * g + 1 : ℕ) : K) = 1 :=
      by_contra fun hne => hv ((mem_sUnitSupport_iff hn_ne v).mpr hne)
    rw [hv_n, one_pow]

end TruthMines.HyperellipticEffectiveShafarevich
