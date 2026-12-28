module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

set_option autoImplicit false

/-!
# Odd-Degree Weierstrass Hyperelliptic Curve Model Definitions

Supporting curve, isomorphism-group, discriminant, integrality, and good-reduction definitions
for `TruthMines.Results.HyperellipticEffectiveShafarevich.Statement`.
-/

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.Core

namespace TruthMines.HyperellipticEffectiveShafarevich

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

private lemma finset_prod_comp_poly {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∏ i ∈ s, f i).comp q = ∏ i ∈ s, (f i).comp q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Polynomial.mul_comp, Finset.prod_cons, ih]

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

/-- Lockhart–von Känel Weierstrass discriminant `Δ(W) = 2^{4g} * discr(P + Q²/4)`
(Lockhart, *Trans. Amer. Math. Soc.* **342**, 1994, Def. 1.6; von Känel, 2014, Section 2, p. 510;
coinciding with `WeierstrassCurve.Δ` for `g = 1`). -/
def Δ (W : OddHyperellipticCurve K g) : K :=
  (2 : K) ^ (4 * g) * W.completedPoly.discr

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

end NumberField

end OddHyperellipticCurve

end TruthMines.HyperellipticEffectiveShafarevich
