import TruthMines.HyperellipticEffectiveShafarevich.EffectiveHyperellipticShafarevich
import TruthMines.EffectiveDynamicalShafarevich.PortraitAndMinimalResultantShafarevich

/-!
# Effective Petsche Cubic Critical Discriminant Shafarevich & Polynomial Minimal Critical Discriminant Bound

This module formalizes Clayton Petsche's standard-form family $\mathcal{F}_{3,\lambda}(K)$ of
degree-$3$ rational maps on $\mathbb{P}^1_K$ fixing $\infty$ with nonzero multiplier
$\lambda \in K^\times$ (*Compos. Math.* **148**(6), 2012, 1880–1896, `arXiv:1109.3226`), together
with Petsche's exact notion of **critically separable good reduction** (requiring separability of
the critical locus **only**, with **no** condition on critical values) and **minimal critical
discriminant** $\Delta(\phi) = \prod_{v \notin S_\lambda} \mathfrak{p}_v^{\delta_v(\phi)}$, and
proves an effective, class-number-free and regulator-free polynomial Shafarevich height bound and
minimal critical discriminant bound:

1. **Petsche's Standard-Form Family $\mathcal{F}_{3,\lambda}(K)$ & $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-Conjugation
   (`PetscheCubicMap`, `AutInf`)**:
   Encodes rational maps $\phi(X) = A(X) / B(X)$ with $A(X) = X^3 + a_2 X^2 + a_1 X + a_0$ and
   $B(X) = \lambda X^2 + b_1 X + b_0$ ($\lambda \in K^\times$) satisfying Petsche's conditions
   **(F1)** $\gcd(A, B) = 1$ (`IsCoprime`), **(F2)** $\infty$ fixed of multiplier $\lambda$,
   **(F3)** $2 \lambda a_2 = (3 - \lambda) b_1$ ($a_2 = \frac{3 - \lambda}{2\lambda} b_1$), and
   **(F4)** $\Delta_{A,B} := \mathrm{disc}(W_{A,B}) \ne 0$ where
   $W_{A,B} = B A' - A B' = \lambda X^4 + 2 b_1 X^3 + \dots$, establishes the exact left
   `MulAction` of $\mathrm{Aut}^\infty(\mathbb{P}^1_K) = \{x \mapsto \alpha x + \beta\}$, and
   proves Petsche's Proposition 4(b) scaling law $\Delta_{A^\sigma, B^\sigma} = \alpha^{12} \Delta_{A,B}$.
2. **Critically Separable Good Reduction & Minimal Critical Discriminant
   (`HasCriticallySeparableGoodReductionAt`, `petscheLocalMinCritDiscrOrd`, `petscheLogMinCritDiscr`)**:
   Formalizes Petsche's polar set $S_\lambda = \{v \mid v(\lambda) > 1\}$, local $v$-integrality,
   critically separable good reduction outside $S$ ($\exists \sigma \in \mathrm{Aut}^\infty(\mathbb{P}^1_K)$
   with $(A^\sigma, B^\sigma) \in \mathcal{O}_v[X]^2$ and $v(\Delta_{A^\sigma, B^\sigma}) = 1$),
   the minimal critical discriminant valuation $\delta_v(\phi)$ for $v \notin S_\lambda$, the
   intrinsic bad-reduction support `petscheCritSepBadPlaces φ` (supported strictly on $\phi$'s own
   critically separable bad places outside $S_\lambda$), and
   `petscheLogMinCritDiscr φ = (1 / [K : ℚ]) ∑_{v ∉ S_λ} δ_v(φ) log N(v)`.
3. **Centering Translation, Depressed Quartic Wronskian & Catalan-$2$ Quadratic Integral Bound**:
   Translating by $\tau_c(x) = x + \frac{b_1}{2\lambda}$ simultaneously kills $b_1$ and (by **(F3)**)
   $a_2$, making the monic quartic Wronskian $f_1(X) = \lambda^{-1} W_{A_c, B_c}(X)$ monic,
   separable, degree $4$, and depressed ($f_1.\mathrm{coeff}\; 3 = 0$). Weighted Minkowski scaling
   on $f_1$ combined with the Catalan-$2$ monic quadratic relation
   $A_1^2 + C_2 A_1 - 3 C_0 = 0$ yields a centered $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-conjugate
   model $\phi_{\mathrm{std}}$ over $K$ with $(A_{\mathrm{std}}, \lambda^{-1} B_{\mathrm{std}}) \in
   \mathcal{O}_K[X]^2$ (hence $v$-integral at every $v \notin S_\lambda$) without Borel class-group
   coset representatives or critical-value hypotheses.
4. **Explicit-Constant Petsche Theorem 1 & Intrinsic Radical-Norm Bound on `petscheLogMinCritDiscr`
   (`explicitPetscheCubicConst`, `petsche_cubic_effective_shafarevich`,
   `finite_autInf_isom_classes_petsche_cubic`, `petsche_cubic_logMinCritDiscr_bound`)**:
   Feeding $f_1$ into the $n = 4$ ($m_4 = 24$) explicit-constant 3-root sub-exponential $abc$
   invariant bound `explicit_depressed_projective_invariants_height_bound` establishes explicit
   closed-form polynomial bounds in $|\mathrm{discr}(K)|^{24 + \varepsilon}$,
   $\exp((46 + 2\varepsilon) d_{\max} h(\lambda))$, and $(\prod_{v \in S} N(v))^{23 + \varepsilon}$
   on the model height and `petscheLogMinCritDiscr φ`, yields a constructive Northcott proof of
   Petsche's Theorem 1 for $d = 3$ with explicit height bounds, and bounds
   $\frac{1}{[K : \mathbb{Q}]} \log \mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))$ unconditionally in
   terms of $\phi$'s own radical norm $\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))^{23 + \varepsilon}$
   (an exponential bound on $\mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))$, analogous to von Känel's
   2014 hyperelliptic minimal-discriminant bound, whereas Petsche's open Conjecture 1 asks for a
   bound on `petscheLogMinCritDiscr φ` linear in
   $\log \mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))$).
-/

set_option autoImplicit false

universe u

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
open NumberField Polynomial MeasureTheory
open TruthMines.Core
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich

namespace TruthMines.EffectiveDynamicalShafarevich

/-! ## Section 1: Petsche's Standard-Form Family $\mathcal{F}_{3,\lambda}(K)$ & $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$ -/

/-- The affine automorphism group $\mathrm{Aut}^\infty(\mathbb{P}^1_K) = \{x \mapsto \alpha x + \beta
\mid \alpha \in K^\times, \beta \in K\}$ stabilizing $\infty \in \mathbb{P}^1(K)$
(Petsche, *Compos. Math.* **148**(6), 2012, §2.1, p. 4). -/
structure AutInf (K : Type*) [Field K] where
  α : Kˣ
  β : K

@[ext]
lemma AutInf.ext {K : Type*} [Field K] {σ τ : AutInf K}
    (hα : σ.α = τ.α) (hβ : σ.β = τ.β) : σ = τ := by
  cases σ; cases τ; simp only [AutInf.mk.injEq]; exact ⟨hα, hβ⟩

instance {K : Type*} [Field K] : Group (AutInf K) where
  one := ⟨1, 0⟩
  mul σ τ := ⟨σ.α * τ.α, σ.α.1 * τ.β + σ.β⟩
  inv σ := ⟨σ.α⁻¹, -(σ.α⁻¹).1 * σ.β⟩
  mul_assoc a b c := by
    apply AutInf.ext
    · exact mul_assoc a.α b.α c.α
    · change (a.α.1 * b.α.1) * c.β + (a.α.1 * b.β + a.β) =
        a.α.1 * (b.α.1 * c.β + b.β) + a.β
      ring
  one_mul a := by
    apply AutInf.ext
    · exact one_mul a.α
    · change (1 : K) * a.β + 0 = a.β; ring
  mul_one a := by
    apply AutInf.ext
    · exact mul_one a.α
    · change a.α.1 * 0 + a.β = a.β; ring
  inv_mul_cancel a := by
    apply AutInf.ext
    · exact inv_mul_cancel a.α
    · change (a.α⁻¹).1 * a.β + (-(a.α⁻¹).1 * a.β) = 0; ring

@[simp]
lemma AutInf.one_α {K : Type*} [Field K] : (1 : AutInf K).α = 1 := rfl

@[simp]
lemma AutInf.one_β {K : Type*} [Field K] : (1 : AutInf K).β = 0 := rfl

@[simp]
lemma AutInf.mul_α {K : Type*} [Field K] (σ τ : AutInf K) : (σ * τ).α = σ.α * τ.α := rfl

@[simp]
lemma AutInf.mul_β {K : Type*} [Field K] (σ τ : AutInf K) :
    (σ * τ).β = σ.α.1 * τ.β + σ.β := rfl

@[simp]
lemma AutInf.inv_α {K : Type*} [Field K] (σ : AutInf K) : (σ⁻¹).α = σ.α⁻¹ := rfl

@[simp]
lemma AutInf.inv_β {K : Type*} [Field K] (σ : AutInf K) :
    (σ⁻¹).β = -(σ.α⁻¹).1 * σ.β := rfl

/-- Any common root of `(A, B)` forces a double root in `B * A' - A * B'`; hence separability of
the Wronskian `B * A.derivative - A * B.derivative` implies `IsCoprime A B`. -/
lemma isCoprime_of_wronskian_separable {K : Type*} [Field K] {A B : K[X]}
    (hsep : (B * A.derivative - A * B.derivative).Separable) :
    IsCoprime A B := by
  by_contra hnot
  let Ω := AlgebraicClosure K
  let ι := algebraMap K Ω
  have hnot_Ω : ¬ IsCoprime (A.map ι) (B.map ι) := fun hcop_Ω =>
    hnot ((Polynomial.isCoprime_map ι).mp hcop_Ω)
  let g : Polynomial Ω := EuclideanDomain.gcd (A.map ι) (B.map ι)
  have hg_dvd_A : g ∣ A.map ι := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_B : g ∣ B.map ι := EuclideanDomain.gcd_dvd_right _ _
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    have hA0 : A.map ι = 0 := zero_dvd_iff.mp (hg0 ▸ hg_dvd_A)
    have hB0 : B.map ι = 0 := zero_dvd_iff.mp (hg0 ▸ hg_dvd_B)
    have hW_sep : ((B * A.derivative - A * B.derivative).map ι).Separable := hsep.map
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      hA0, hB0, zero_mul, zero_mul, sub_zero] at hW_sep
    rcases hW_sep with ⟨u0, v0, h01⟩
    rw [Polynomial.derivative_zero, mul_zero, mul_zero, add_zero] at h01
    exact zero_ne_one h01
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    apply hnot_Ω
    rcases hu with ⟨u, hu_eq⟩
    have hbez :
        (A.map ι) * EuclideanDomain.gcdA (A.map ι) (B.map ι) +
          (B.map ι) * EuclideanDomain.gcdB (A.map ι) (B.map ι) = g :=
      (EuclideanDomain.gcd_eq_gcd_ab (A.map ι) (B.map ι)).symm
    refine ⟨(↑(u⁻¹) : Polynomial Ω) * EuclideanDomain.gcdA (A.map ι) (B.map ι),
      (↑(u⁻¹) : Polynomial Ω) * EuclideanDomain.gcdB (A.map ι) (B.map ι), ?_⟩
    calc
      ((↑(u⁻¹) : Polynomial Ω) * EuclideanDomain.gcdA (A.map ι) (B.map ι)) * A.map ι +
          ((↑(u⁻¹) : Polynomial Ω) * EuclideanDomain.gcdB (A.map ι) (B.map ι)) * B.map ι
        = (↑(u⁻¹) : Polynomial Ω) * ((A.map ι) * EuclideanDomain.gcdA (A.map ι) (B.map ι) +
            (B.map ι) * EuclideanDomain.gcdB (A.map ι) (B.map ι)) := by ring
      _ = (↑(u⁻¹) : Polynomial Ω) * (↑u : Polynomial Ω) := by rw [hbez, ← hu_eq]
      _ = 1 := Units.inv_mul u
  have hg_deg_ne : g.degree ≠ 0 := fun hd0 =>
    hg_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root g hg_deg_ne
  have hlin_dvd_g : (X - C r : Polynomial Ω) ∣ g := Polynomial.dvd_iff_isRoot.mpr hr_root
  rcases hlin_dvd_g.trans hg_dvd_A with ⟨P, hP⟩
  rcases hlin_dvd_g.trans hg_dvd_B with ⟨Q, hQ⟩
  have hW_map :
      (B * A.derivative - A * B.derivative).map ι =
        (B.map ι) * (A.map ι).derivative - (A.map ι) * (B.map ι).derivative := by
    simp [Polynomial.derivative_map]
  have hW_sep : ((B.map ι) * (A.map ι).derivative - (A.map ι) * (B.map ι).derivative).Separable :=
    hW_map ▸ (hsep.map (f := ι))
  let H : Polynomial Ω := Q * P.derivative - P * Q.derivative
  have hW_sq :
      (B.map ι) * (A.map ι).derivative - (A.map ι) * (B.map ι).derivative =
        (X - C r) ^ 2 * H := by
    have hdP : ((X - C r) * P).derivative = P + (X - C r) * P.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have hdQ : ((X - C r) * Q).derivative = Q + (X - C r) * Q.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    rw [hP, hQ, hdP, hdQ]
    dsimp only [H]
    ring
  have hdvd_W : (X - C r) ∣ (B.map ι) * (A.map ι).derivative - (A.map ι) * (B.map ι).derivative :=
    ⟨(X - C r) * H, by rw [hW_sq]; ring⟩
  have hdvd_dW :
      (X - C r) ∣
        ((B.map ι) * (A.map ι).derivative - (A.map ι) * (B.map ι).derivative).derivative := by
    rw [hW_sq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    refine ⟨2 * H + (X - C r) * H.derivative, ?_⟩
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, map_ofNat]
    ring
  rcases hW_sep with ⟨uW, vW, hbezW⟩
  have hu_lin : IsUnit (X - C r : Polynomial Ω) := by
    rcases hdvd_W with ⟨q1, hq1⟩
    rcases hdvd_dW with ⟨q2, hq2⟩
    have hmul : (X - C r) * (uW * q1 + vW * q2) = 1 := by
      calc
        (X - C r) * (uW * q1 + vW * q2)
          = uW * ((X - C r) * q1) + vW * ((X - C r) * q2) := by ring
        _ = 1 := by rw [← hq1, ← hq2, hbezW]
    exact ⟨⟨X - C r, uW * q1 + vW * q2, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  have hdeg0 := Polynomial.degree_eq_zero_of_isUnit hu_lin
  rw [Polynomial.degree_X_sub_C] at hdeg0
  exact one_ne_zero hdeg0

/-- Exact discriminant scaling `(C c * h).discr = c ^ 6 * h.discr` for any monic quartic `h : K[X]`
and `c ≠ 0`, and equivalence `(C c * h).discr ≠ 0 ↔ h.Separable` over `[Field K] [CharZero K]`. -/
lemma discr_C_mul_quartic {K : Type*} [Field K] [CharZero K]
    {h : K[X]} (hmon : h.Monic) (hdeg : h.natDegree = 4) {c : K} (hc : c ≠ 0) :
    (C c * h).discr = c ^ 6 * h.discr := by
  have hdeg_pos : 0 < h.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide
  have hc_deg : (C c * h).natDegree = 4 := by
    rw [Polynomial.natDegree_C_mul hc, hdeg]
  have hc_ne : C c * h ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hmon.ne_zero
  have hc_deg_pos : 0 < (C c * h).degree := by
    rw [Polynomial.degree_eq_natDegree hc_ne, hc_deg]; decide
  have hc_lc : (C c * h).leadingCoeff = c := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hres1 := Polynomial.resultant_deriv hdeg_pos
  have hres2 := Polynomial.resultant_deriv hc_deg_pos
  rw [hdeg, hmon.leadingCoeff] at hres1
  rw [hc_deg, hc_lc, Polynomial.derivative_C_mul,
    Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right, hres1] at hres2
  have hsign : ((-1 : K) ^ (4 * (4 - 1) / 2)) = 1 := by norm_num
  rw [hsign] at hres2
  apply mul_left_cancel₀ hc
  linear_combination -hres2

lemma quartic_discr_ne_zero_iff_separable {K : Type*} [Field K] [CharZero K]
    {W : K[X]} (hdeg : W.natDegree = 4) :
    W.discr ≠ 0 ↔ W.Separable := by
  have hW_ne : W ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hlc_ne : W.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW_ne
  have hdeg_pos : 0 < W.degree := by
    rw [Polynomial.degree_eq_natDegree hW_ne, hdeg]; decide
  have hdW_coeff3 : W.derivative.coeff 3 = 4 * W.coeff 4 := by
    rw [Polynomial.coeff_derivative]; norm_num; ring
  have hW4_ne : W.coeff 4 ≠ 0 := by rwa [← hdeg]
  have hdW3_ne : W.derivative.coeff 3 ≠ 0 := by
    rw [hdW_coeff3]; exact mul_ne_zero (by norm_num) hW4_ne
  have hdW_deg : W.derivative.natDegree = 3 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hdW3_ne)
    have hle := Polynomial.natDegree_derivative_le W
    omega
  have hres := Polynomial.resultant_deriv hdeg_pos
  have hsign : (-1 : K) ^ (W.natDegree * (W.natDegree - 1) / 2) = 1 := by
    rw [hdeg]; norm_num
  have hsub : W.natDegree - 1 = W.derivative.natDegree := by omega
  rw [hsign, one_mul, hsub] at hres
  change Polynomial.resultant W W.derivative = _ at hres
  constructor
  · intro hdiscr
    have hres_ne : Polynomial.resultant W W.derivative ≠ 0 := by
      rw [hres]; exact mul_ne_zero hlc_ne hdiscr
    by_contra hnot_sep
    apply hres_ne
    exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hW_ne, hnot_sep⟩
  · intro hsep hdiscr0
    have hres0 : Polynomial.resultant W W.derivative = 0 := by
      rw [hres, hdiscr0, mul_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp hres0).2 hsep

/-- **Petsche's Standard-Form Cubic Family $\mathcal{F}_{3,\lambda}(K)$**
(Petsche, *Compos. Math.* **148**(6), 2012, §2.1, pp. 3–4, specialized to $d = 3$):
Represents $\phi(X) = A(X) / B(X)$ with
$A(X) = X^3 + a_2 X^2 + a_1 X + a_0$ and $B(X) = \lambda X^2 + b_1 X + b_0$ ($\lambda \in K^\times$)
satisfying:
- **(F1)** `coprime`: $\gcd(A, B) = 1$ ($\deg(\phi) = 3$),
- **(F2)** $\infty$ is fixed with multiplier $\lambda \ne 0$ (`hlam`),
- **(F3)** `f3_cond`: $2 \lambda a_2 = (3 - \lambda) b_1$ ($a_2 = \frac{3 - \lambda}{2\lambda} b_1$), and
- **(F4)** `critDiscr_ne_zero`: $\Delta_{A,B} := \mathrm{disc}(B A' - A B') \ne 0$. -/
structure PetscheCubicMap (K : Type*) [Field K] (lam : K) where
  hlam : lam ≠ 0
  a₂ : K
  a₁ : K
  a₀ : K
  b₁ : K
  b₀ : K
  coprime :
    IsCoprime (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) (C lam * X ^ 2 + C b₁ * X + C b₀)
  f3_cond : 2 * lam * a₂ = (3 - lam) * b₁
  critDiscr_ne_zero :
    ((C lam * X ^ 2 + C b₁ * X + C b₀) *
        (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).derivative -
      (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) *
        (C lam * X ^ 2 + C b₁ * X + C b₀).derivative).discr ≠ 0

namespace PetscheCubicMap

@[ext]
lemma ext {K : Type*} [Field K] {lam : K} {φ ψ : PetscheCubicMap K lam}
    (ha₂ : φ.a₂ = ψ.a₂) (ha₁ : φ.a₁ = ψ.a₁) (ha₀ : φ.a₀ = ψ.a₀)
    (hb₁ : φ.b₁ = ψ.b₁) (hb₀ : φ.b₀ = ψ.b₀) : φ = ψ := by
  cases φ; cases ψ
  simp only [PetscheCubicMap.mk.injEq]
  exact ⟨ha₂, ha₁, ha₀, hb₁, hb₀⟩

/-- Numerator $A(X) = X^3 + a_2 X^2 + a_1 X + a_0$. -/
def numPoly {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : K[X] :=
  X ^ 3 + C φ.a₂ * X ^ 2 + C φ.a₁ * X + C φ.a₀

/-- Denominator $B(X) = \lambda X^2 + b_1 X + b_0$. -/
def denPoly {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : K[X] :=
  C lam * X ^ 2 + C φ.b₁ * X + C φ.b₀

/-- Affine Wronskian polynomial $W_{A,B}(X) = B(X) A'(X) - A(X) B'(X)$ defining the finite critical
locus of $\phi = A / B$ (Petsche 2012, p. 4). -/
def wronskianPoly {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : K[X] :=
  φ.denPoly * φ.numPoly.derivative - φ.numPoly * φ.denPoly.derivative

/-- Monic quartic Wronskian $\lambda^{-1} W_{A,B}(X) = X^4 + \dots$. -/
def monicWronskian {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : K[X] :=
  C (lam⁻¹) * φ.wronskianPoly

/-- Critical discriminant $\Delta_{A,B} := \mathrm{disc}(W_{A,B})$ (Petsche 2012, p. 4). -/
def critDiscr {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : K :=
  φ.wronskianPoly.discr

lemma wronskianPoly_eq {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.wronskianPoly =
      C lam * X ^ 4 + C (2 * φ.b₁) * X ^ 3 +
        C (3 * φ.b₀ - lam * φ.a₁ + φ.a₂ * φ.b₁) * X ^ 2 +
        C (2 * φ.a₂ * φ.b₀ - 2 * lam * φ.a₀) * X +
        C (φ.a₁ * φ.b₀ - φ.a₀ * φ.b₁) := by
  simp only [wronskianPoly, numPoly, denPoly,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_C, Nat.cast_ofNat, map_add, map_sub, map_mul, map_ofNat]
  ring

lemma wronskianPoly_natDegree {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.wronskianPoly.natDegree = 4 := by
  rw [φ.wronskianPoly_eq]
  compute_degree!
  exact φ.hlam

lemma wronskianPoly_leadingCoeff {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.wronskianPoly.leadingCoeff = lam := by
  rw [Polynomial.leadingCoeff, φ.wronskianPoly_natDegree, φ.wronskianPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

lemma wronskianPoly_eq_C_lam_mul {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.wronskianPoly = C lam * φ.monicWronskian := by
  dsimp only [monicWronskian]
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ φ.hlam, Polynomial.C_1, one_mul]

lemma monicWronskian_natDegree {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.monicWronskian.natDegree = 4 := by
  dsimp only [monicWronskian]
  rw [Polynomial.natDegree_C_mul (inv_ne_zero φ.hlam), φ.wronskianPoly_natDegree]

lemma monicWronskian_monic {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) :
    φ.monicWronskian.Monic := by
  dsimp only [monicWronskian]
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    φ.wronskianPoly_leadingCoeff, inv_mul_cancel₀ φ.hlam]

lemma wronskianPoly_separable {K : Type*} [Field K] [CharZero K]
    {lam : K} (φ : PetscheCubicMap K lam) :
    φ.wronskianPoly.Separable :=
  (quartic_discr_ne_zero_iff_separable φ.wronskianPoly_natDegree).mp φ.critDiscr_ne_zero

lemma monicWronskian_separable {K : Type*} [Field K] [CharZero K]
    {lam : K} (φ : PetscheCubicMap K lam) :
    φ.monicWronskian.Separable := by
  have hsep := φ.wronskianPoly_separable
  rw [φ.wronskianPoly_eq_C_lam_mul] at hsep
  exact Polynomial.Separable.of_mul_right hsep

lemma critDiscr_eq_lam_pow_six_mul {K : Type*} [Field K] [CharZero K]
    {lam : K} (φ : PetscheCubicMap K lam) :
    φ.critDiscr = lam ^ 6 * φ.monicWronskian.discr := by
  dsimp only [critDiscr]
  conv_lhs => rw [φ.wronskianPoly_eq_C_lam_mul]
  exact discr_C_mul_quartic φ.monicWronskian_monic φ.monicWronskian_natDegree φ.hlam

end PetscheCubicMap

namespace PetscheCubicMap

/-- Left conjugation action of $\sigma(x) = \alpha x + \beta \in \mathrm{Aut}^\infty(\mathbb{P}^1_K)$
on $\phi = (A, B) \in \mathcal{F}_{3,\lambda}(K)$:
$A^\sigma(X) = \alpha^3 A(\alpha^{-1}(X - \beta)) + \alpha^2 \beta B(\alpha^{-1}(X - \beta))$,
$B^\sigma(X) = \alpha^2 B(\alpha^{-1}(X - \beta))$
(Petsche, *Compos. Math.* **148**(6), 2012, Proposition 4, pp. 4–5). -/
def autInfAct {K : Type*} [Field K] [CharZero K] {lam : K}
    (σ : AutInf K) (φ : PetscheCubicMap K lam) : PetscheCubicMap K lam :=
  let α : K := σ.α.1
  let β : K := σ.β
  let a₂' : K := α * φ.a₂ - (3 - lam) * β
  let a₁' : K := α ^ 2 * φ.a₁ + (α * φ.b₁ - 2 * α * φ.a₂) * β + (3 - 2 * lam) * β ^ 2
  let a₀' : K :=
    α ^ 3 * φ.a₀ + (α ^ 2 * φ.b₀ - α ^ 2 * φ.a₁) * β +
      (α * φ.a₂ - α * φ.b₁) * β ^ 2 + (lam - 1) * β ^ 3
  let b₁' : K := α * φ.b₁ - 2 * lam * β
  let b₀' : K := lam * β ^ 2 - α * φ.b₁ * β + α ^ 2 * φ.b₀
  have hW_eq :
      (C lam * X ^ 2 + C b₁' * X + C b₀') *
          (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀').derivative -
        (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀') *
          (C lam * X ^ 2 + C b₁' * X + C b₀').derivative =
      C lam * affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
        (-((σ.α⁻¹ : Kˣ) : K) * β) := by
    have hα_ne : α ≠ 0 := σ.α.ne_zero
    have hα_inv : ((σ.α⁻¹ : Kˣ) : K) = α⁻¹ := Units.val_inv_eq_inv_val σ.α
    unfold affineScalePoly
    rw [φ.monicWronskian_natDegree, hα_inv, inv_inv]
    dsimp only [monicWronskian]
    rw [φ.wronskianPoly_eq]
    apply Polynomial.funext
    intro x
    simp only [a₂', a₁', a₀', b₁', b₀', Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
      Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_zero]
    field_simp [φ.hlam, hα_ne]
    ring
  have hscale_mon :
      (affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
        (-((σ.α⁻¹ : Kˣ) : K) * β)).Monic :=
    affineScalePoly_monic φ.monicWronskian_monic (σ.α⁻¹).ne_zero _
  have hscale_deg :
      (affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
        (-((σ.α⁻¹ : Kˣ) : K) * β)).natDegree = 4 := by
    rw [affineScalePoly_natDegree _ (σ.α⁻¹).ne_zero, φ.monicWronskian_natDegree]
  have hscale_sep :
      (affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
        (-((σ.α⁻¹ : Kˣ) : K) * β)).Separable :=
    affineScalePoly_separable φ.monicWronskian_monic φ.monicWronskian_separable
      (σ.α⁻¹).ne_zero _
  have hdiscr_eq :
      ((C lam * X ^ 2 + C b₁' * X + C b₀') *
          (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀').derivative -
        (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀') *
          (C lam * X ^ 2 + C b₁' * X + C b₀').derivative).discr =
      (α ^ 12) * φ.critDiscr := by
    rw [hW_eq, discr_C_mul_quartic hscale_mon hscale_deg φ.hlam,
      affineScalePoly_discr φ.monicWronskian_monic φ.monicWronskian_separable
        (by rw [φ.monicWronskian_natDegree]; omega) (σ.α⁻¹).ne_zero _,
      φ.monicWronskian_natDegree, φ.critDiscr_eq_lam_pow_six_mul]
    have hα_inv : (((σ.α⁻¹ : Kˣ) : K))⁻¹ = α := by
      rw [Units.val_inv_eq_inv_val, inv_inv]
    rw [hα_inv]
    ring
  have hdiscr_ne :
      ((C lam * X ^ 2 + C b₁' * X + C b₀') *
          (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀').derivative -
        (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀') *
          (C lam * X ^ 2 + C b₁' * X + C b₀').derivative).discr ≠ 0 := by
    rw [hdiscr_eq]
    exact mul_ne_zero (pow_ne_zero 12 σ.α.ne_zero) φ.critDiscr_ne_zero
  have hW_sep :
      ((C lam * X ^ 2 + C b₁' * X + C b₀') *
          (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀').derivative -
        (X ^ 3 + C a₂' * X ^ 2 + C a₁' * X + C a₀') *
          (C lam * X ^ 2 + C b₁' * X + C b₀').derivative).Separable := by
    rw [hW_eq]
    rcases hscale_sep with ⟨uS, vS, hbezS⟩
    refine ⟨C (lam⁻¹) * uS, C (lam⁻¹) * vS, ?_⟩
    rw [Polynomial.derivative_C_mul]
    calc
      C lam⁻¹ * uS *
          (C lam *
            affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K) (-((σ.α⁻¹ : Kˣ) : K) * β)) +
          C lam⁻¹ * vS *
            (C lam *
              (affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
                (-((σ.α⁻¹ : Kˣ) : K) * β)).derivative)
        = (C lam⁻¹ * C lam) *
            (uS *
                affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K) (-((σ.α⁻¹ : Kˣ) : K) * β) +
              vS *
                (affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K)
                  (-((σ.α⁻¹ : Kˣ) : K) * β)).derivative) := by ring
      _ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ φ.hlam, Polynomial.C_1, one_mul, hbezS]
  { hlam := φ.hlam
    a₂ := a₂'
    a₁ := a₁'
    a₀ := a₀'
    b₁ := b₁'
    b₀ := b₀'
    coprime := isCoprime_of_wronskian_separable hW_sep
    f3_cond := by
      dsimp only [a₂', b₁']
      linear_combination α * φ.f3_cond
    critDiscr_ne_zero := hdiscr_ne }

instance {K : Type*} [Field K] [CharZero K] {lam : K} :
    MulAction (AutInf K) (PetscheCubicMap K lam) where
  smul := autInfAct
  one_smul φ := by
    change autInfAct 1 φ = φ
    apply PetscheCubicMap.ext <;>
      (dsimp only [autInfAct, AutInf.one_α, AutInf.one_β]; simp only [Units.val_one]; ring)
  mul_smul σ τ φ := by
    change autInfAct (σ * τ) φ = autInfAct σ (autInfAct τ φ)
    apply PetscheCubicMap.ext <;>
      (dsimp only [autInfAct, AutInf.mul_α, AutInf.mul_β]; simp only [Units.val_mul]; ring)

lemma smul_monicWronskian {K : Type*} [Field K] [CharZero K] {lam : K}
    (σ : AutInf K) (φ : PetscheCubicMap K lam) :
    (σ • φ).monicWronskian =
      affineScalePoly φ.monicWronskian ((σ.α⁻¹ : Kˣ) : K) (-((σ.α⁻¹ : Kˣ) : K) * σ.β) := by
  have hα_ne : σ.α.1 ≠ 0 := σ.α.ne_zero
  have hα_inv : ((σ.α⁻¹ : Kˣ) : K) = (σ.α.1)⁻¹ := Units.val_inv_eq_inv_val σ.α
  unfold affineScalePoly
  rw [φ.monicWronskian_natDegree, hα_inv, inv_inv]
  dsimp only [monicWronskian]
  rw [(σ • φ).wronskianPoly_eq, φ.wronskianPoly_eq]
  apply Polynomial.funext
  intro x
  change (C lam⁻¹ * _).eval x = _
  dsimp only [HSMul.hSMul, SMul.smul, autInfAct]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
  field_simp [φ.hlam, hα_ne]
  ring

/-- **Petsche Proposition 4(b) Critical Discriminant Scaling Law ($d = 3$)**:
$\Delta_{A^\sigma, B^\sigma} = \alpha^{(2d-2)(2d-3)} \Delta_{A,B} = \alpha^{12} \Delta_{A,B}$. -/
lemma smul_critDiscr {K : Type*} [Field K] [CharZero K] {lam : K}
    (σ : AutInf K) (φ : PetscheCubicMap K lam) :
    (σ • φ).critDiscr = (σ.α.1 ^ 12) * φ.critDiscr := by
  rw [(σ • φ).critDiscr_eq_lam_pow_six_mul, smul_monicWronskian,
    affineScalePoly_discr φ.monicWronskian_monic φ.monicWronskian_separable
      (by rw [φ.monicWronskian_natDegree]; omega) (σ.α⁻¹).ne_zero _,
    φ.monicWronskian_natDegree, φ.critDiscr_eq_lam_pow_six_mul]
  have hα_inv : (((σ.α⁻¹ : Kˣ) : K))⁻¹ = σ.α.1 := by
    rw [Units.val_inv_eq_inv_val, inv_inv]
  rw [hα_inv]
  ring

/-- $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-isomorphism on $\mathcal{F}_{3,\lambda}(K)$
(Petsche 2012, p. 4). -/
def AutInfIsom {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ ψ : PetscheCubicMap K lam) : Prop :=
  ∃ σ : AutInf K, σ • φ = ψ

lemma AutInfIsom.refl {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) : AutInfIsom φ φ :=
  ⟨1, one_smul _ φ⟩

lemma AutInfIsom.symm {K : Type*} [Field K] [CharZero K] {lam : K}
    {φ ψ : PetscheCubicMap K lam} (h : AutInfIsom φ ψ) : AutInfIsom ψ φ := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, inv_smul_smul σ φ⟩

lemma AutInfIsom.trans {K : Type*} [Field K] [CharZero K] {lam : K}
    {φ ψ χ : PetscheCubicMap K lam}
    (h₁ : AutInfIsom φ ψ) (h₂ : AutInfIsom ψ χ) : AutInfIsom φ χ := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, mul_smul σ₂ σ₁ φ⟩

/-! ## Section 2: Critically Separable Good Reduction & Minimal Critical Discriminant -/

/-- Local $\mathcal{O}_v$-integrality of a standard-form pair $(A, B) \in \mathcal{F}_{3,\lambda}(K)$:
$\lambda \in \mathcal{O}_v$ and all coefficients of $A$ and $B$ lie in $\mathcal{O}_v$. -/
def IsIntegralAtPlace {K : Type*} [Field K] [NumberField K] {lam : K}
    (φ : PetscheCubicMap K lam) (v : FinitePlace K) : Prop :=
  v lam ≤ 1 ∧ v φ.a₂ ≤ 1 ∧ v φ.a₁ ≤ 1 ∧ v φ.a₀ ≤ 1 ∧ v φ.b₁ ≤ 1 ∧ v φ.b₀ ≤ 1

lemma finitePlace_mul_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (x * y) ≤ 1 := by
  rw [map_mul]
  have hx0 : 0 ≤ v x := apply_nonneg v x
  have hy0 : 0 ≤ v y := apply_nonneg v y
  nlinarith

private lemma finitePlace_sub_le {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg, ← map_neg_eq_map v y]
  exact FinitePlace.add_le v x (-y)

/-- Non-archimedean integrality of `P.discr` for any polynomial `P : K[X]` with `v`-integral
coefficients (`∀ k, v (P.coeff k) ≤ 1`). -/
lemma finitePlace_poly_discr_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {P : K[X]} (hP : ∀ k : ℕ, v (P.coeff k) ≤ 1) :
    v P.discr ≤ 1 := by
  have hv_nat : ∀ m : ℕ, v (m : K) ≤ 1 := fun m => by
    have hcoe : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by norm_cast
    rw [hcoe, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)
  have hentry_syl : ∀ (f g : K[X]) (m n : ℕ),
      (∀ k, v (f.coeff k) ≤ 1) → (∀ k, v (g.coeff k) ≤ 1) →
      ∀ i j : Fin (m + n), v (Polynomial.sylvester f g m n i j) ≤ 1 := by
    intro f g m n hf hg i j
    dsimp only [Polynomial.sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [map_zero]; exact zero_le_one
    | right j₂ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [map_zero]; exact zero_le_one
  have hdP : ∀ k : ℕ, v (P.derivative.coeff k) ≤ 1 := by
    intro k
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    exact finitePlace_mul_le_one v (hP (k + 1)) (hv_nat (k + 1))
  have hentry : ∀ i j, v (P.sylvesterDeriv i j) ≤ 1 := by
    intro i j
    unfold Polynomial.sylvesterDeriv
    by_cases hn : P.natDegree = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte, Matrix.updateRow_apply]
      split_ifs with h1 h2 h3
      · rw [map_one]
      · exact hv_nat P.natDegree
      · rw [map_zero]; exact zero_le_one
      · exact hentry_syl P.derivative P (P.natDegree - 1) P.natDegree hdP hP i j
  have hfin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → K),
      (∀ x ∈ s, v (f x) ≤ 1) → v (∑ x ∈ s, f x) ≤ 1 := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.sum_cons]
      exact (FinitePlace.add_le v (f a) (∑ x ∈ t, f x)).trans
        (max_le (hf a (Finset.mem_cons_self a t))
          (ih fun x hx => hf x (Finset.mem_cons_of_mem hx)))
  have hfin_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → K),
      (∀ x ∈ s, v (f x) ≤ 1) → v (∏ x ∈ s, f x) ≤ 1 := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.prod_cons]
      exact finitePlace_mul_le_one v (hf a (Finset.mem_cons_self a t))
        (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))
  unfold Polynomial.discr
  rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, mul_one, Matrix.det_apply]
  refine hfin_sum Finset.univ _ fun σ _ => ?_
  have hsign : Equiv.Perm.sign σ = 1 ∨ Equiv.Perm.sign σ = -1 := Int.units_eq_one_or _
  rcases hsign with hs | hs
  · rw [Units.smul_def, hs, Units.val_one, one_zsmul]
    exact hfin_prod Finset.univ _ fun i _ => hentry (σ i) i
  · rw [Units.smul_def, hs, Units.val_neg, Units.val_one, neg_one_zsmul, map_neg_eq_map]
    exact hfin_prod Finset.univ _ fun i _ => hentry (σ i) i

lemma finitePlace_wronskianPoly_coeff_le_one {K : Type*} [Field K] [NumberField K] {lam : K}
    {φ : PetscheCubicMap K lam} {v : FinitePlace K} (hint : φ.IsIntegralAtPlace v) (k : ℕ) :
    v (φ.wronskianPoly.coeff k) ≤ 1 := by
  obtain ⟨hv_lam, hv_a2, hv_a1, hv_a0, hv_b1, hv_b0⟩ := hint
  have hv_nat : ∀ m : ℕ, v (m : K) ≤ 1 := fun m => by
    have hcoe : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by norm_cast
    rw [hcoe, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)
  rw [φ.wronskianPoly_eq]
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    exact (finitePlace_sub_le v _ _).trans
      (max_le (finitePlace_mul_le_one v hv_a1 hv_b0) (finitePlace_mul_le_one v hv_a0 hv_b1))
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    exact (finitePlace_sub_le v _ _).trans
      (max_le
        (finitePlace_mul_le_one v (finitePlace_mul_le_one v (hv_nat 2) hv_a2) hv_b0)
        (finitePlace_mul_le_one v (finitePlace_mul_le_one v (hv_nat 2) hv_lam) hv_a0))
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    exact (FinitePlace.add_le v _ _).trans
      (max_le
        ((finitePlace_sub_le v _ _).trans
          (max_le (finitePlace_mul_le_one v (hv_nat 3) hv_b0)
            (finitePlace_mul_le_one v hv_lam hv_a1)))
        (finitePlace_mul_le_one v hv_a2 hv_b1))
  · have hc :
        (C lam * X ^ 4 + C (2 * φ.b₁) * X ^ 3 +
            C (3 * φ.b₀ - lam * φ.a₁ + φ.a₂ * φ.b₁) * X ^ 2 +
            C (2 * φ.a₂ * φ.b₀ - 2 * lam * φ.a₀) * X +
            C (φ.a₁ * φ.b₀ - φ.a₀ * φ.b₁)).coeff 3 =
          ((2 : ℕ) : K) * φ.b₁ := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hc]
    exact finitePlace_mul_le_one v (hv_nat 2) hv_b1
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    exact hv_lam
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num

lemma finitePlace_critDiscr_le_one {K : Type*} [Field K] [NumberField K] {lam : K}
    {φ : PetscheCubicMap K lam} {v : FinitePlace K} (hint : φ.IsIntegralAtPlace v) :
    v φ.critDiscr ≤ 1 :=
  finitePlace_poly_discr_le_one v (finitePlace_wronskianPoly_coeff_le_one hint)

/-- **Petsche's Critically Separable Good Reduction at $v$**
(Petsche, *Compos. Math.* **148**(6), 2012, §2.1, pp. 4–5 & Proposition 4(a)):
$\phi \in \mathcal{F}_{3,\lambda}(K)$ has critically separable good reduction at $v$ iff there
exists a global $K$-automorphism $\sigma \in \mathrm{Aut}^\infty(\mathbb{P}^1_K)$ such that
$(A^\sigma, B^\sigma)$ has coefficients in $\mathcal{O}_v$ (including $\lambda \in \mathcal{O}_v$)
and $v(\Delta_{A^\sigma, B^\sigma}) = 1$. (Following Petsche §2.1, $\sigma$ is taken in
$\mathrm{Aut}^\infty(\mathbb{P}^1_K)$; by $v$-adic density of $K^\times \times K$ in
$K_v^\times \times K_v$ and $\Delta_{A^\sigma, B^\sigma} = \alpha^{12} \Delta_{A,B}$, this is
equivalent to the corresponding condition over $\mathrm{Aut}^\infty(\mathbb{P}^1_{K_v})$.)
Critically, this imposes **no** condition on the critical values of $\phi$. -/
def HasCriticallySeparableGoodReductionAt {K : Type*} [Field K] [NumberField K] {lam : K}
    (φ : PetscheCubicMap K lam) (v : FinitePlace K) : Prop :=
  ∃ σ : AutInf K, (σ • φ).IsIntegralAtPlace v ∧ v (σ • φ).critDiscr = 1

/-- Critically separable good reduction at every finite place outside $S$. -/
def HasCriticallySeparableGoodReductionOutside {K : Type*} [Field K] [NumberField K] {lam : K}
    (φ : PetscheCubicMap K lam) (S : Finset (FinitePlace K)) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → φ.HasCriticallySeparableGoodReductionAt v

/-- Petsche's polar place set $S_\lambda := \{v \mid \lambda \notin \mathcal{O}_v\} =
\{v \mid v(\lambda) > 1\}$ (Petsche 2012, §6, p. 19). -/
def petschePolarPlaces {K : Type*} [Field K] [NumberField K] (lam : K) (hlam : lam ≠ 0) :
    Finset (FinitePlace K) :=
  (sUnitSupport lam hlam).filter fun v => 1 < v lam

lemma notMem_petschePolarPlaces_iff {K : Type*} [Field K] [NumberField K]
    {lam : K} (hlam : lam ≠ 0) (v : FinitePlace K) :
    v ∉ petschePolarPlaces lam hlam ↔ v lam ≤ 1 := by
  unfold petschePolarPlaces
  rw [Finset.mem_filter]
  constructor
  · intro hnot
    by_contra hgt
    push Not at hgt
    have hv_ne1 : v lam ≠ 1 := ne_of_gt hgt
    exact hnot ⟨(mem_sUnitSupport_iff hlam v).mpr hv_ne1, hgt⟩
  · intro hle hmem
    linarith [hmem.2]

/-- Simultaneous global scaling giving an $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-conjugate of $\phi$
that is $v$-integral at **every** finite place $v \notin S_\lambda$ (`v lam ≤ 1`). -/
lemma exists_global_nonpolar_integral_autInf_model {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) :
    ∃ σ₀ : AutInf K, ∀ v : FinitePlace K, v lam ≤ 1 → (σ₀ • φ).IsIntegralAtPlace v := by
  let vec : Fin 6 → K := ![1, φ.a₂, φ.a₁, φ.a₀, φ.b₁, φ.b₀]
  obtain ⟨c, hc_ne, hc_int, _⟩ := exists_integral_projective_scale_height_le vec
  let σ₀ : AutInf K := ⟨Units.mk0 c hc_ne, 0⟩
  refine ⟨σ₀, fun v hv_lam => ?_⟩
  have hvc : v c ≤ 1 := by simpa [vec] using hc_int 0 v
  have hva2 : v (c * φ.a₂) ≤ 1 := by simpa [vec] using hc_int 1 v
  have hva1 : v (c * φ.a₁) ≤ 1 := by simpa [vec] using hc_int 2 v
  have hva0 : v (c * φ.a₀) ≤ 1 := by simpa [vec] using hc_int 3 v
  have hvb1 : v (c * φ.b₁) ≤ 1 := by simpa [vec] using hc_int 4 v
  have hvb0 : v (c * φ.b₀) ≤ 1 := by simpa [vec] using hc_int 5 v
  have ha2_eq : (σ₀ • φ).a₂ = c * φ.a₂ := by
    change c * φ.a₂ - (3 - lam) * 0 = c * φ.a₂; ring
  have ha1_eq : (σ₀ • φ).a₁ = c * (c * φ.a₁) := by
    change c ^ 2 * φ.a₁ + (c * φ.b₁ - 2 * c * φ.a₂) * 0 + (3 - 2 * lam) * 0 ^ 2 = c * (c * φ.a₁)
    ring
  have ha0_eq : (σ₀ • φ).a₀ = c * (c * (c * φ.a₀)) := by
    change c ^ 3 * φ.a₀ + (c ^ 2 * φ.b₀ - c ^ 2 * φ.a₁) * 0 +
      (c * φ.a₂ - c * φ.b₁) * 0 ^ 2 + (lam - 1) * 0 ^ 3 = c * (c * (c * φ.a₀))
    ring
  have hb1_eq : (σ₀ • φ).b₁ = c * φ.b₁ := by
    change c * φ.b₁ - 2 * lam * 0 = c * φ.b₁; ring
  have hb0_eq : (σ₀ • φ).b₀ = c * (c * φ.b₀) := by
    change lam * 0 ^ 2 - c * φ.b₁ * 0 + c ^ 2 * φ.b₀ = c * (c * φ.b₀); ring
  refine ⟨hv_lam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha2_eq]; exact hva2
  · rw [ha1_eq]; exact finitePlace_mul_le_one v hvc hva1
  · rw [ha0_eq]; exact finitePlace_mul_le_one v hvc (finitePlace_mul_le_one v hvc hva0)
  · rw [hb1_eq]; exact hvb1
  · rw [hb0_eq]; exact finitePlace_mul_le_one v hvc hvb0

private lemma exists_nat_critDiscr_ord {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) {v : FinitePlace K} (hv_lam : v lam ≤ 1) :
    ∃ n : ℕ, ∃ σ : AutInf K,
      (σ • φ).IsIntegralAtPlace v ∧ ordPlace v (σ • φ).critDiscr = (n : ℤ) := by
  obtain ⟨σ₀, hσ₀⟩ := φ.exists_global_nonpolar_integral_autInf_model
  have hint := hσ₀ v hv_lam
  have hv_le1 := finitePlace_critDiscr_le_one hint
  have hord_nn : 0 ≤ ordPlace v (σ₀ • φ).critDiscr :=
    (finitePlace_le_one_iff_ordPlace_nonneg v (σ₀ • φ).critDiscr_ne_zero).mp hv_le1
  exact ⟨(ordPlace v (σ₀ • φ).critDiscr).toNat, σ₀, hint,
    (Int.toNat_of_nonneg hord_nn).symm⟩

/-- **Petsche's Local Minimal Critical Discriminant Valuation $\delta_v(\phi)$**
(Petsche, *Compos. Math.* **148**(6), 2012, §6, p. 19):
For $v \notin S_\lambda$ (`v lam ≤ 1`), the minimum of $\mathrm{ord}_v(\Delta_{A^\sigma, B^\sigma})$
over all $\mathcal{O}_v$-integral global conjugates $\sigma \in \mathrm{Aut}^\infty(\mathbb{P}^1_K)$
of $\phi$ (and $0$ for $v \in S_\lambda$; as in Petsche §6, minimizing over
$\mathrm{Aut}^\infty(\mathbb{P}^1_K)$ coincides with minimizing over
$\mathrm{Aut}^\infty(\mathbb{P}^1_{K_v})$ by $v$-adic density of $K^\times \times K$ in
$K_v^\times \times K_v$ and $\Delta_{A^\sigma, B^\sigma} = \alpha^{12} \Delta_{A,B}$). -/
def petscheLocalMinCritDiscrOrd {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) (v : FinitePlace K) : ℕ :=
  if hv : v lam ≤ 1 then Nat.find (φ.exists_nat_critDiscr_ord hv) else 0

lemma petscheLocalMinCritDiscrOrd_le_of_integral {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) {v : FinitePlace K} {σ : AutInf K}
    (hint : (σ • φ).IsIntegralAtPlace v) :
    (φ.petscheLocalMinCritDiscrOrd v : ℤ) ≤ ordPlace v (σ • φ).critDiscr := by
  have hv_lam : v lam ≤ 1 := hint.1
  have hord_nn : 0 ≤ ordPlace v (σ • φ).critDiscr :=
    (finitePlace_le_one_iff_ordPlace_nonneg v (σ • φ).critDiscr_ne_zero).mp
      (finitePlace_critDiscr_le_one hint)
  simp only [petscheLocalMinCritDiscrOrd, hv_lam, ↓reduceDIte]
  have hfind := Nat.find_min' (φ.exists_nat_critDiscr_ord hv_lam)
    ⟨σ, hint, (Int.toNat_of_nonneg hord_nn).symm⟩
  have hcast : ((Nat.find (φ.exists_nat_critDiscr_ord hv_lam) : ℕ) : ℤ) ≤
      ((ordPlace v (σ • φ).critDiscr).toNat : ℤ) := Int.ofNat_le.mpr hfind
  rwa [Int.toNat_of_nonneg hord_nn] at hcast

lemma petscheLocalMinCritDiscrOrd_autInfIsom {K : Type*} [Field K] [NumberField K]
    {lam : K} {φ ψ : PetscheCubicMap K lam} (hiso : AutInfIsom φ ψ) (v : FinitePlace K) :
    φ.petscheLocalMinCritDiscrOrd v = ψ.petscheLocalMinCritDiscrOrd v := by
  by_cases hv_lam : v lam ≤ 1
  · rcases hiso with ⟨τ, rfl⟩
    apply le_antisymm
    · obtain ⟨σ, hint, hord⟩ := Nat.find_spec ((τ • φ).exists_nat_critDiscr_ord hv_lam)
      have h1 : (σ * τ) • φ = σ • (τ • φ) := mul_smul σ τ φ
      have hle := φ.petscheLocalMinCritDiscrOrd_le_of_integral (σ := σ * τ) (h1.symm ▸ hint)
      rw [h1, hord] at hle
      have hfind_eq : (τ • φ).petscheLocalMinCritDiscrOrd v =
          Nat.find ((τ • φ).exists_nat_critDiscr_ord hv_lam) := by
        simp only [petscheLocalMinCritDiscrOrd, hv_lam, ↓reduceDIte]
      rw [hfind_eq]
      exact Int.ofNat_le.mp hle
    · obtain ⟨σ, hint, hord⟩ := Nat.find_spec (φ.exists_nat_critDiscr_ord hv_lam)
      have h1 : (σ * τ⁻¹) • (τ • φ) = σ • φ := by rw [mul_smul, inv_smul_smul]
      have hle := (τ • φ).petscheLocalMinCritDiscrOrd_le_of_integral (σ := σ * τ⁻¹) (h1.symm ▸ hint)
      rw [h1, hord] at hle
      have hfind_eq : φ.petscheLocalMinCritDiscrOrd v =
          Nat.find (φ.exists_nat_critDiscr_ord hv_lam) := by
        simp only [petscheLocalMinCritDiscrOrd, hv_lam, ↓reduceDIte]
      rw [hfind_eq]
      exact Int.ofNat_le.mp hle
  · simp [petscheLocalMinCritDiscrOrd, hv_lam]

lemma petscheLocalMinCritDiscrOrd_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) {v : FinitePlace K} (hv_lam : v lam ≤ 1) :
    φ.petscheLocalMinCritDiscrOrd v = 0 ↔ φ.HasCriticallySeparableGoodReductionAt v := by
  constructor
  · intro h0
    simp only [petscheLocalMinCritDiscrOrd, hv_lam, ↓reduceDIte] at h0
    obtain ⟨σ, hint, hord⟩ := Nat.find_spec (φ.exists_nat_critDiscr_ord hv_lam)
    rw [h0, Nat.cast_zero] at hord
    exact ⟨σ, hint,
      (finitePlace_eq_one_iff_ordPlace_eq_zero v (σ • φ).critDiscr_ne_zero).mpr hord⟩
  · rintro ⟨σ, hint, hunit⟩
    have hle := φ.petscheLocalMinCritDiscrOrd_le_of_integral hint
    have h0 : ordPlace v (σ • φ).critDiscr = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v (σ • φ).critDiscr_ne_zero).mp hunit
    omega

@[irreducible]
private def nonpolarScale {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) : AutInf K :=
  φ.exists_global_nonpolar_integral_autInf_model.choose

private lemma nonpolarScale_integral {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) {v : FinitePlace K} (hv : v lam ≤ 1) :
    (φ.nonpolarScale • φ).IsIntegralAtPlace v := by
  unfold nonpolarScale
  exact φ.exists_global_nonpolar_integral_autInf_model.choose_spec v hv

/-- **Petsche's Intrinsic Critically Separable Bad-Place Support (`petscheCritSepBadPlaces φ`)**:
The finite set of places $v \notin S_\lambda$ at which $\delta_v(\phi) > 0$ (equivalently, where
$\phi$ does **not** have critically separable good reduction), i.e., the prime support of Petsche's
minimal critical discriminant ideal $\Delta(\phi) = \prod_{v \notin S_\lambda} \mathfrak{p}_v^{\delta_v(\phi)}$
(Petsche 2012, p. 19). -/
def petscheCritSepBadPlaces {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) : Finset (FinitePlace K) :=
  (sUnitSupport (φ.nonpolarScale • φ).critDiscr (φ.nonpolarScale • φ).critDiscr_ne_zero).filter
    fun v => φ.petscheLocalMinCritDiscrOrd v ≠ 0

lemma mem_petscheCritSepBadPlaces_iff_ord_ne_zero {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) (v : FinitePlace K) :
    v ∈ φ.petscheCritSepBadPlaces ↔ φ.petscheLocalMinCritDiscrOrd v ≠ 0 := by
  unfold petscheCritSepBadPlaces
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hne => ⟨?_, hne⟩⟩
  have hv_lam : v lam ≤ 1 := by
    by_contra hnot
    have h0 : φ.petscheLocalMinCritDiscrOrd v = 0 := by
      simp only [petscheLocalMinCritDiscrOrd, hnot, ↓reduceDIte]
    exact hne h0
  by_contra hnot_supp
  have hspec := φ.nonpolarScale_integral hv_lam
  have hord0 : ordPlace v (φ.nonpolarScale • φ).critDiscr = 0 :=
    ordPlace_eq_zero_of_notMem_sUnitSupport (φ.nonpolarScale • φ).critDiscr_ne_zero hnot_supp
  have hle := φ.petscheLocalMinCritDiscrOrd_le_of_integral hspec
  omega

lemma mem_petscheCritSepBadPlaces_iff {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) (v : FinitePlace K) :
    v ∈ φ.petscheCritSepBadPlaces ↔
      v ∉ petschePolarPlaces lam φ.hlam ∧ ¬ φ.HasCriticallySeparableGoodReductionAt v := by
  rw [φ.mem_petscheCritSepBadPlaces_iff_ord_ne_zero, notMem_petschePolarPlaces_iff]
  by_cases hv_lam : v lam ≤ 1
  · simp only [hv_lam, true_and, ne_eq, φ.petscheLocalMinCritDiscrOrd_eq_zero_iff hv_lam]
  · simp [petscheLocalMinCritDiscrOrd, hv_lam]

/-- **Petsche's Degree-Normalized Logarithmic Minimal Critical Discriminant**
`petscheLogMinCritDiscr φ = (1 / [K : ℚ]) * ∑_{v ∉ S_λ} δ_v(φ) * log N(v) = (1 / [K : ℚ]) * log N_{K/ℚ}(Δ(φ))`
(Petsche, *Compos. Math.* **148**(6), 2012, §6, p. 19). -/
def petscheLogMinCritDiscr {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) : ℝ :=
  (∑ v ∈ φ.petscheCritSepBadPlaces,
    (φ.petscheLocalMinCritDiscrOrd v : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
    (Module.finrank ℚ K : ℝ)

lemma petscheLogMinCritDiscr_nonneg {K : Type*} [Field K] [NumberField K]
    {lam : K} (φ : PetscheCubicMap K lam) :
    0 ≤ φ.petscheLogMinCritDiscr := by
  unfold petscheLogMinCritDiscr
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    (finrank_rat_cast_pos K).le
  exact Real.log_nonneg
    (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

lemma petscheLogMinCritDiscr_autInfIsom {K : Type*} [Field K] [NumberField K]
    {lam : K} {φ ψ : PetscheCubicMap K lam} (hiso : AutInfIsom φ ψ) :
    φ.petscheLogMinCritDiscr = ψ.petscheLogMinCritDiscr := by
  have hbad_eq : φ.petscheCritSepBadPlaces = ψ.petscheCritSepBadPlaces := by
    ext v
    rw [φ.mem_petscheCritSepBadPlaces_iff_ord_ne_zero,
      ψ.mem_petscheCritSepBadPlaces_iff_ord_ne_zero,
      petscheLocalMinCritDiscrOrd_autInfIsom hiso v]
  unfold petscheLogMinCritDiscr
  rw [hbad_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [petscheLocalMinCritDiscrOrd_autInfIsom hiso v]

end PetscheCubicMap

/-! ## Section 3: Centering Translation, Depressed Quartic Wronskian & Catalan-$2$ Integral Bound -/

namespace PetscheCubicMap

/-- Canonical translation $\tau_c(x) = x + \frac{b_1}{2\lambda} \in \mathrm{Aut}^\infty(\mathbb{P}^1_K)$
eliminating $b_1$ and (by **(F3)**) $a_2$. -/
def centerTrans {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) : AutInf K :=
  ⟨1, φ.b₁ / (2 * lam)⟩

/-- Centered representative $\phi_c := \tau_c \bullet \phi \in \mathcal{F}_{3,\lambda}(K)$ with
$a_{2,c} = 0$ and $b_{1,c} = 0$. -/
def centered {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) : PetscheCubicMap K lam :=
  φ.centerTrans • φ

lemma centered_b₁ {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) : φ.centered.b₁ = 0 := by
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero φ.hlam
  change (1 : K) * φ.b₁ - 2 * lam * (φ.b₁ / (2 * lam)) = 0
  rw [one_mul, mul_div_cancel₀ _ h2lam, sub_self]

lemma centered_a₂ {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) : φ.centered.a₂ = 0 := by
  have hf3 := φ.centered.f3_cond
  rw [φ.centered_b₁, mul_zero] at hf3
  exact (mul_eq_zero.mp hf3).resolve_left (mul_ne_zero two_ne_zero φ.hlam)

lemma monicWronskian_eq_of_centered {K : Type*} [Field K] [CharZero K] {lam : K}
    {ψ : PetscheCubicMap K lam} (ha₂ : ψ.a₂ = 0) (hb₁ : ψ.b₁ = 0) :
    ψ.monicWronskian =
      X ^ 4 + C ((3 * ψ.b₀ - lam * ψ.a₁) / lam) * X ^ 2 +
        C (-2 * ψ.a₀) * X + C (ψ.a₁ * ψ.b₀ / lam) := by
  dsimp only [monicWronskian]
  rw [ψ.wronskianPoly_eq, ha₂, hb₁]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  field_simp [ψ.hlam]
  ring

lemma centered_monicWronskian_coeff_three {K : Type*} [Field K] [CharZero K] {lam : K}
    (φ : PetscheCubicMap K lam) :
    φ.centered.monicWronskian.coeff 3 = 0 := by
  rw [monicWronskian_eq_of_centered φ.centered_a₂ φ.centered_b₁]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- **Catalan-$2$ Quadratic Wronskian Syzygies** for any centered map $\psi \in \mathcal{F}_{3,\lambda}(K)$
($a_2 = b_1 = 0$) and $f = \psi.\mathrm{monicWronskian}$:
1. $2 a_0 = -f.\mathrm{coeff}\; 1$,
2. $a_1^2 + (f.\mathrm{coeff}\; 2) a_1 - 3 (f.\mathrm{coeff}\; 0) = 0$, and
3. $3 b_0 = \lambda (a_1 + f.\mathrm{coeff}\; 2)$. -/
lemma catalan_quadratic_syzygies {K : Type*} [Field K] [CharZero K] {lam : K}
    {ψ : PetscheCubicMap K lam} (ha₂ : ψ.a₂ = 0) (hb₁ : ψ.b₁ = 0) :
    let f := ψ.monicWronskian
    2 * ψ.a₀ = -f.coeff 1 ∧
      ψ.a₁ ^ 2 + f.coeff 2 * ψ.a₁ - 3 * f.coeff 0 = 0 ∧
      3 * ψ.b₀ = lam * (ψ.a₁ + f.coeff 2) := by
  intro f
  have hf := monicWronskian_eq_of_centered ha₂ hb₁
  have hc0 : f.coeff 0 = ψ.a₁ * ψ.b₀ / lam := by
    dsimp only [f]; rw [hf]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : f.coeff 1 = -2 * ψ.a₀ := by
    dsimp only [f]; rw [hf]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc2 : f.coeff 2 = (3 * ψ.b₀ - lam * ψ.a₁) / lam := by
    dsimp only [f]; rw [hf]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  rw [hc0, hc1, hc2]
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [ψ.hlam]; ring
  · field_simp [ψ.hlam]; ring

end PetscheCubicMap

/-- Any $K$-rational root $x$ of a monic $\mathcal{O}_K$-integral quadratic
$x^2 + c_2 x - 3 c_0 = 0$ ($v(c_2) \le 1$, $v(c_0) \le 1$ at all finite places $v$) is globally
$\mathcal{O}_K$-integral (`∀ v, v x ≤ 1`) and satisfies
`absoluteLogHeight x ≤ Real.log 4 + absoluteLogHeight c₂ + absoluteLogHeight c₀`. -/
lemma quadratic_root_integrality_and_height_le {K : Type*} [Field K] [NumberField K]
    {x c₂ c₀ : K} (hq : x ^ 2 + c₂ * x - 3 * c₀ = 0)
    (hc₂_int : ∀ v : FinitePlace K, v c₂ ≤ 1)
    (hc₀_int : ∀ v : FinitePlace K, v c₀ ≤ 1) :
    (∀ v : FinitePlace K, v x ≤ 1) ∧
      absoluteLogHeight x ≤
        Real.log 4 + absoluteLogHeight c₂ + absoluteLogHeight c₀ := by
  have hsq : x ^ 2 = -(c₂ * x) + 3 * c₀ := by linear_combination hq
  have hx_int : ∀ v : FinitePlace K, v x ≤ 1 := by
    intro v
    by_contra hgt
    push Not at hgt
    have hv3 : v (3 : K) ≤ 1 := by
      have hcoe : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := by norm_cast
      rw [hcoe, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (3 : 𝓞 K)
    have h1 : v (x ^ 2) ≤ max (v c₂ * v x) (v c₀) := by
      rw [hsq]
      calc
        v (-(c₂ * x) + 3 * c₀)
          ≤ max (v (-(c₂ * x))) (v (3 * c₀)) := FinitePlace.add_le v _ _
        _ = max (v c₂ * v x) (v (3 : K) * v c₀) := by
            rw [map_neg_eq_map, map_mul, map_mul]
        _ ≤ max (v c₂ * v x) (v c₀) :=
            max_le_max_left _ (mul_le_of_le_one_left (apply_nonneg v _) hv3)
    rw [map_pow] at h1
    have hle_vx : max (v c₂ * v x) (v c₀) ≤ v x :=
      max_le (mul_le_of_le_one_left (apply_nonneg v _) (hc₂_int v)) ((hc₀_int v).trans hgt.le)
    have h2 : v x ^ 2 ≤ v x := h1.trans hle_vx
    nlinarith
  refine ⟨hx_int, ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [absoluteLogHeight_zero]
    have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ absoluteLogHeight c₂ := absoluteLogHeight_nonneg c₂
    have h3 : 0 ≤ absoluteLogHeight c₀ := absoluteLogHeight_nonneg c₀
    linarith
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold absoluteLogHeight
  have hlog4_sum :
      Real.log 4 = (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 4) /
        (Module.finrank ℚ K : ℝ) := by
    rw [← Finset.sum_mul, show (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ)
      from by exact_mod_cast InfinitePlace.sum_mult_eq (K := K),
      mul_div_cancel_left₀ _ hd_pos.ne']
  -- Direct `logHeight₁` bound at infinite and finite places
  have hLH_x := NumberField.logHeight₁_eq x
  have hLH_c2 := NumberField.logHeight₁_eq c₂
  have hLH_c0 := NumberField.logHeight₁_eq c₀
  have hfin_x : (∑ᶠ v : FinitePlace K, Real.posLog (v x)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v =>
      (Real.posLog_eq_zero_iff (v x)).mpr
        (by rw [abs_of_nonneg (apply_nonneg v x)]; exact hx_int v)
  have hfin_c2_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c₂) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  have hfin_c0_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c₀) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  have hinf_bound :
      ∀ w : InfinitePlace K,
        Real.posLog (w x) ≤ Real.log 4 + Real.posLog (w c₂) + Real.posLog (w c₀) := by
    intro w
    by_cases hwx : w x ≤ 1
    · have hp0 : Real.posLog (w x) = 0 :=
        (Real.posLog_eq_zero_iff (w x)).mpr
          (by rw [abs_of_nonneg (apply_nonneg w x)]; exact hwx)
      rw [hp0]
      have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith [@Real.posLog_nonneg (w c₂), @Real.posLog_nonneg (w c₀)]
    · push Not at hwx
      have hwx_pos : 0 < w x := zero_lt_one.trans hwx
      have hw_sq : w x ^ 2 ≤ w c₂ * w x + 3 * w c₀ := by
        have hw3 : w (3 : K) ≤ 3 := by
          have h3 : (3 : K) = 1 + 1 + 1 := by norm_num
          rw [h3]
          calc
            w.1 (1 + 1 + 1) ≤ w.1 (1 + 1) + w.1 1 := w.1.add_le _ _
            _ ≤ w.1 1 + w.1 1 + w.1 1 := by linarith [w.1.add_le (1 : K) 1]
            _ = 3 := by rw [w.1.map_one]; norm_num
        calc
          w x ^ 2 = w (x ^ 2) := (map_pow w x 2).symm
          _ = w.1 (-(c₂ * x) + 3 * c₀) := by rw [hsq]; rfl
          _ ≤ w.1 (-(c₂ * x)) + w.1 (3 * c₀) := w.1.add_le _ _
          _ = w c₂ * w x + w (3 : K) * w c₀ := by
              rw [w.1.map_neg, w.1.map_mul, w.1.map_mul]; rfl
          _ ≤ w c₂ * w x + 3 * w c₀ := by
              nlinarith [apply_nonneg w c₀]
      have hw_lin : w x ≤ w c₂ + 3 * w c₀ := by
        have h1 : w x * w x ≤ (w c₂ + 3 * w c₀) * w x := by
          nlinarith [apply_nonneg w c₀]
        exact le_of_mul_le_mul_right h1 hwx_pos
      let M₂ : ℝ := max 1 (w c₂)
      let M₀ : ℝ := max 1 (w c₀)
      have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
      have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
      have hw_le_prod : w x ≤ 4 * M₂ * M₀ := by
        have hc2_le : w c₂ ≤ M₂ * M₀ :=
          (le_max_right 1 (w c₂)).trans (le_mul_of_one_le_right (zero_le_one.trans hM₂_ge1) hM₀_ge1)
        have hc0_le : w c₀ ≤ M₂ * M₀ :=
          (le_max_right 1 (w c₀)).trans (le_mul_of_one_le_left (zero_le_one.trans hM₀_ge1) hM₂_ge1)
        linarith
      have hpos_wx : Real.posLog (w x) = Real.log (w x) :=
        max_eq_right (Real.log_nonneg hwx.le)
      have hlog_le := Real.log_le_log hwx_pos hw_le_prod
      rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hM₀_ge1).ne',
        Real.log_mul (by norm_num) (zero_lt_one.trans_le hM₂_ge1).ne'] at hlog_le
      have hlog_M₂ : Real.log M₂ = Real.posLog (w c₂) := by
        dsimp only [M₂, Real.posLog]
        by_cases h : w c₂ ≤ 1
        · rw [max_eq_left h, Real.log_one, max_eq_left]
          by_cases h0 : w c₂ = 0
          · simp [h0]
          · exact Real.log_nonpos (apply_nonneg w c₂) h
        · push Not at h
          rw [max_eq_right h.le, max_eq_right (Real.log_nonneg h.le)]
      have hlog_M₀ : Real.log M₀ = Real.posLog (w c₀) := by
        dsimp only [M₀, Real.posLog]
        by_cases h : w c₀ ≤ 1
        · rw [max_eq_left h, Real.log_one, max_eq_left]
          by_cases h0 : w c₀ = 0
          · simp [h0]
          · exact Real.log_nonpos (apply_nonneg w c₀) h
        · push Not at h
          rw [max_eq_right h.le, max_eq_right (Real.log_nonneg h.le)]
      rw [hpos_wx]; linarith
  have hsum_inf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) ≤
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 4) +
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w c₂)) +
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w c₀)) := by
    calc
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x))
        ≤ ∑ w : InfinitePlace K,
            (w.mult : ℝ) * (Real.log 4 + Real.posLog (w c₂) + Real.posLog (w c₀)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hinf_bound w) (Nat.cast_nonneg _)
      _ = (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 4) +
            (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w c₂)) +
            (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w c₀)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
  have hLH_le :
      Height.logHeight₁ x ≤
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 4) +
          Height.logHeight₁ c₂ + Height.logHeight₁ c₀ := by
    linarith
  calc
    Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)
      ≤ ((∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 4) +
          Height.logHeight₁ c₂ + Height.logHeight₁ c₀) / (Module.finrank ℚ K : ℝ) :=
        div_le_div_of_nonneg_right hLH_le hd_pos.le
    _ = Real.log 4 + Height.logHeight₁ c₂ / (Module.finrank ℚ K : ℝ) +
          Height.logHeight₁ c₀ / (Module.finrank ℚ K : ℝ) := by
        rw [add_div, add_div, ← hlog4_sum]

/-- Product of norms of primes in `sUnitSupport lam hlam` bounded in terms of `absoluteLogHeight lam`:
`∏ v ∈ sUnitSupport lam hlam, N(v) ≤ exp (2 * [K : ℚ] * absoluteLogHeight lam)`. -/
lemma prod_absNorm_sUnitSupport_le_exp_height {K : Type*} [Field K] [NumberField K]
    {lam : K} (hlam : lam ≠ 0) :
    (∏ v ∈ sUnitSupport lam hlam, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      Real.exp (2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam) := by
  let S_l := sUnitSupport lam hlam
  have hper_v :
      ∀ v ∈ S_l,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          Real.posLog (v lam) + Real.posLog (v (lam⁻¹)) := by
    intro v hv
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hord_ne : ordPlace v lam ≠ 0 := by
      intro h0
      exact ((mem_sUnitSupport_iff hlam v).mp hv)
        ((finitePlace_eq_one_iff_ordPlace_eq_zero v hlam).mpr h0)
    by_cases hneg : ordPlace v lam < 0
    · have hge1 : (1 : ℝ) ≤ ((-ordPlace v lam : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ -ordPlace v lam by omega)
      have hmax : ((-ordPlace v lam : ℤ) : ℝ) ≤
          ((max (0 : ℤ) (-ordPlace v lam) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right (0 : ℤ) (-ordPlace v lam)
      have hpos := max_zero_neg_ordPlace_mul_log_eq_posLog v hlam
      have h1 : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.posLog (v lam) := by
        calc
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
            = 1 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := (one_mul _).symm
          _ ≤ ((max (0 : ℤ) (-ordPlace v lam) : ℤ) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
              mul_le_mul_of_nonneg_right (hge1.trans hmax) hlog_nn
          _ = Real.posLog (v lam) := hpos
      linarith [@Real.posLog_nonneg (v (lam⁻¹))]
    · have hord_pos : 1 ≤ ordPlace v lam := by omega
      have hinv_ne : lam⁻¹ ≠ 0 := inv_ne_zero hlam
      have hord_inv : ordPlace v (lam⁻¹) = -ordPlace v lam := by
        have hm := ordPlace_mul v hlam hinv_ne
        rw [mul_inv_cancel₀ hlam,
          ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at hm
        omega
      have hge1 : (1 : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v (lam⁻¹)) : ℤ) : ℝ) := by
        rw [hord_inv, neg_neg]
        have h1 : (1 : ℤ) ≤ max 0 (ordPlace v lam) := hord_pos.trans (le_max_right _ _)
        exact_mod_cast h1
      have hpos := max_zero_neg_ordPlace_mul_log_eq_posLog v hinv_ne
      have h1 : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          Real.posLog (v (lam⁻¹)) := by
        calc
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
            = 1 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := (one_mul _).symm
          _ ≤ ((max (0 : ℤ) (-ordPlace v (lam⁻¹)) : ℤ) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
              mul_le_mul_of_nonneg_right hge1 hlog_nn
          _ = Real.posLog (v (lam⁻¹)) := hpos
      linarith [@Real.posLog_nonneg (v lam)]
  have hsum_log :
      (∑ v ∈ S_l, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam := by
    calc
      (∑ v ∈ S_l, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ v ∈ S_l, (Real.posLog (v lam) + Real.posLog (v (lam⁻¹))) :=
          Finset.sum_le_sum hper_v
      _ = (∑ v ∈ S_l, Real.posLog (v lam)) + (∑ v ∈ S_l, Real.posLog (v (lam⁻¹))) :=
          Finset.sum_add_distrib
      _ ≤ Height.logHeight₁ lam + Height.logHeight₁ (lam⁻¹) :=
          add_le_add (sum_posLog_finitePlace_le_logHeight₁ S_l lam)
            (sum_posLog_finitePlace_le_logHeight₁ S_l (lam⁻¹))
      _ = (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam +
            (Module.finrank ℚ K : ℝ) * absoluteLogHeight (lam⁻¹) := by
          rw [logHeight₁_eq_finrank_mul_absoluteLogHeight,
            logHeight₁_eq_finrank_mul_absoluteLogHeight]
      _ = 2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam := by
          rw [absoluteLogHeight_inv]; ring
  have hprod_pos : (0 : ℝ) < ∏ v ∈ S_l, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Finset.prod_pos fun v _ => by
      exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  rw [← Real.exp_log hprod_pos,
    Real.log_prod fun v _ => (by
      exact_mod_cast (Nat.zero_lt_of_lt
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne')]
  exact Real.exp_le_exp.mpr hsum_log

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Weighted Minkowski $\mathcal{O}_K$-Integral Scaling for Depressed Monic Separable Quartics**:
Given a depressed monic separable quartic $f_1 : K[X]$ (`f₁.Monic`, `f₁.Separable`,
`f₁.natDegree = 4`, `f₁.coeff 3 = 0`) that admits local $v$-integral unit-discriminant affine
rescalings outside $S_{\mathrm{eff}}$, extracts $u \in K^\times$ via Minkowski's convex-body
theorem on the weighted fractional ideal $\prod_v \mathfrak{p}_v^{-m_v}$
($m_v = \min_{2 \le k \le 4, c_{4-k} \ne 0} \lfloor \mathrm{ord}_v(c_{4-k}) / k \rfloor$) such that
$f_u := \mathrm{affineScalePoly}\; f_1\; (u^{-1})\; 0$ is globally $\mathcal{O}_K$-integral with
explicit class-number-free and regulator-free Weil height bound. -/
theorem exists_scaled_depressed_quartic_height_le
    {K : Type*} [Field K] [NumberField K]
    {f₁ : K[X]} (hf₁_mon : f₁.Monic) (hf₁_sep : f₁.Separable)
    (hf₁_deg : f₁.natDegree = 4) (hf₁_sub : f₁.coeff 3 = 0)
    (S_eff : Finset (FinitePlace K))
    (hlocal : ∀ v : FinitePlace K, v ∉ S_eff →
      ∃ (a_v b_v : K), a_v ≠ 0 ∧
        (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
        v (affineScalePoly f₁ a_v b_v).discr = 1) :
    ∃ u : K, u ≠ 0 ∧
      (∀ (i : ℕ) (v : FinitePlace K), v ((affineScalePoly f₁ (u⁻¹) 0).coeff i) ≤ 1) ∧
      (∀ i : ℕ,
        absoluteLogHeight ((affineScalePoly f₁ (u⁻¹) 0).coeff i) ≤
          4 * (Real.log 3 +
            Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
            siegelLogConductor S_eff + Real.log 2 +
            (1 / 6 : ℝ) *
              ∑ k ∈ Finset.Icc 2 4,
                absoluteLogHeight (projectiveRootInvariant f₁ k))) := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := finrank_rat_cast_pos K
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  let Δ₁ : K := f₁.discr
  have hΔ₁ : Δ₁ ≠ 0 := by
    have hsep4 : f₁.discr ≠ 0 ↔ f₁.Separable := quartic_discr_ne_zero_iff_separable hf₁_deg
    exact hsep4.mpr hf₁_sep
  let T_nz : Finset ℕ := (Finset.Icc 2 4).filter fun k => f₁.coeff (4 - k) ≠ 0
  have hT_ne : T_nz.Nonempty := by
    obtain ⟨k, hk, hne⟩ :=
      exists_mem_Icc_sub_coeff_ne_zero_of_depressed_separable hf₁_mon hf₁_sep hf₁_deg (by omega)
        (by simpa using hf₁_sub)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
  let m_exp : FinitePlace K → ℤ := fun v =>
    T_nz.inf' hT_ne fun k => ⌊(ordPlace v (f₁.coeff (4 - k)) : ℝ) / (k : ℝ)⌋
  have hm_le_ord :
      ∀ (v : FinitePlace K) {k : ℕ}, k ∈ T_nz →
        (k : ℤ) * m_exp v ≤ ordPlace v (f₁.coeff (4 - k)) := by
    intro v k hk
    have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hreal : (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (4 - k)) : ℝ) / (k : ℝ) :=
      (Int.cast_le.mpr (Finset.inf'_le _ hk)).trans (Int.floor_le _)
    have hmul : (k : ℝ) * (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (4 - k)) : ℝ) := by
      have h := (le_div_iff₀ hk_pos).mp hreal; linarith
    exact_mod_cast hmul
  let S_bad : Finset (FinitePlace K) := S_eff ∪ sUnitSupport (2 : K) two_ne_zero
  let coeffSupp : ℕ → Finset (FinitePlace K) := fun k =>
    if hk : f₁.coeff (4 - k) ≠ 0 then sUnitSupport (f₁.coeff (4 - k)) hk else ∅
  let S_supp : Finset (FinitePlace K) :=
    S_bad ∪ sUnitSupport Δ₁ hΔ₁ ∪ T_nz.biUnion coeffSupp
  have hm_zero_outside : ∀ v : FinitePlace K, v ∉ S_supp → m_exp v = 0 := by
    intro v hv_not
    have hzero_k : ∀ k ∈ T_nz, ⌊(ordPlace v (f₁.coeff (4 - k)) : ℝ) / (k : ℝ)⌋ = 0 := by
      intro k hk
      have hk_ne : f₁.coeff (4 - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hv_not_k : v ∉ sUnitSupport (f₁.coeff (4 - k)) hk_ne := fun hvk =>
        hv_not (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hk, by simpa [coeffSupp, hk_ne] using hvk⟩))
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hk_ne hv_not_k]; simp
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀⟩ := hT_ne
      exact (Finset.inf'_le _ hk₀).trans_eq (hzero_k k₀ hk₀)
    · exact Finset.le_inf' hT_ne _ fun k hk => (hzero_k k hk).ge
  have hcomp_scale_coeff :
      ∀ (P : K[X]) (a : K) (j : ℕ), (P.comp (C a * X)).coeff j = P.coeff j * a ^ j := by
    intro P a j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  have hm_outside_Sbad :
      ∀ v : FinitePlace K, v ∉ S_bad → -12 * m_exp v ≤ -ordPlace v Δ₁ := by
    intro v hv_not_bad
    have hv_notS : v ∉ S_eff := fun h => hv_not_bad (Finset.mem_union_left _ h)
    have hv_not2 : v ∉ sUnitSupport (2 : K) two_ne_zero :=
      fun h => hv_not_bad (Finset.mem_union_right _ h)
    have hv2 : v (2 : K) = 1 :=
      by_contra fun hne => hv_not2 ((mem_sUnitSupport_iff two_ne_zero v).mpr hne)
    have hv4 : v (4 : K) = 1 := by
      have h4 : (4 : K) = (2 : K) * (2 : K) := by norm_num
      rw [h4, map_mul, hv2, one_mul]
    obtain ⟨a_v, b_v, ha_v, hg_coeff, hg_discr⟩ := hlocal v hv_notS
    let t_v : K := a_v⁻¹ * b_v
    let f_1v : K[X] := affineScalePoly f₁ a_v 0
    let g_v : K[X] := affineScalePoly f₁ a_v b_v
    have hgv_comp : g_v = f_1v.comp (X + C t_v) := by
      have h1 : f_1v.comp (X + C t_v) = affineScalePoly f_1v 1 t_v := by
        unfold affineScalePoly; simp
      rw [h1]; dsimp only [f_1v]
      rw [affineScalePoly_comp_mul f₁ one_ne_zero ha_v t_v 0, mul_one, add_zero]
      dsimp only [t_v, g_v]; rw [mul_inv_cancel_left₀ ha_v]
    have hf1v_mon : f_1v.Monic := affineScalePoly_monic hf₁_mon ha_v 0
    have hf1v_deg : f_1v.natDegree = 4 := by
      dsimp only [f_1v]; rw [affineScalePoly_natDegree f₁ ha_v 0, hf₁_deg]
    have hf1v_sub : f_1v.coeff 3 = 0 := by
      dsimp only [f_1v, affineScalePoly]
      rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
        hcomp_scale_coeff f₁ a_v 3, hf₁_sub, zero_mul, mul_zero]
    have hgv_sub : g_v.coeff 3 = (4 : K) * t_v := by
      have h := coeff_comp_X_add_C_subleading hf1v_mon hf1v_deg (by omega) t_v
      rw [← hgv_comp, hf1v_sub, zero_add] at h
      simpa using h
    have hvt_le1 : v t_v ≤ 1 := by
      have h1 : v (g_v.coeff 3) ≤ 1 := hg_coeff 3
      rwa [hgv_sub, map_mul, hv4, one_mul] at h1
    have hf1v_back : f_1v = g_v.comp (X + C (-t_v)) := by
      rw [hgv_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hlin : X + C (-t_v) + C t_v = (X : K[X]) := by
        rw [add_assoc, ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0, add_zero]
      rw [hlin, Polynomial.comp_X]
    have hf1v_int : ∀ i : ℕ, v (f_1v.coeff i) ≤ 1 := by
      rw [hf1v_back]
      exact finitePlace_comp_X_add_C_coeff_le_one v hg_coeff
        (by rw [map_neg_eq_map]; exact hvt_le1)
    let r_v : ℤ := ordPlace v a_v
    have hord_av_inv : ordPlace v (a_v⁻¹) = -r_v := by
      have h1 := ordPlace_mul v ha_v (inv_ne_zero ha_v)
      rw [mul_inv_cancel₀ ha_v,
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at h1
      dsimp only [r_v]; omega
    have hrv_le_m : r_v ≤ m_exp v := by
      refine Finset.le_inf' hT_ne _ fun k hk => ?_
      have hk_le4 : k ≤ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hck_ne : f₁.coeff (4 - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hf1v_ck_eq : f_1v.coeff (4 - k) = (a_v⁻¹) ^ k * f₁.coeff (4 - k) := by
        dsimp only [f_1v, affineScalePoly]
        rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
          hcomp_scale_coeff f₁ a_v (4 - k)]
        have hsplit : (a_v⁻¹) ^ 4 = (a_v⁻¹) ^ k * (a_v⁻¹) ^ (4 - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le4]
        rw [hsplit, mul_comm (f₁.coeff (4 - k)), mul_assoc ((a_v⁻¹) ^ k),
          ← mul_assoc ((a_v⁻¹) ^ (4 - k)), ← mul_pow, inv_mul_cancel₀ ha_v, one_pow, one_mul]
      have hf1v_ck_ne : f_1v.coeff (4 - k) ≠ 0 := by
        rw [hf1v_ck_eq]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha_v)) hck_ne
      have hord_nn : 0 ≤ ordPlace v (f_1v.coeff (4 - k)) :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hf1v_ck_ne).mp (hf1v_int (4 - k))
      rw [hf1v_ck_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero ha_v)) hck_ne,
        ordPlace_pow v (inv_ne_zero ha_v) k, hord_av_inv] at hord_nn
      have hkr : (k : ℤ) * r_v ≤ ordPlace v (f₁.coeff (4 - k)) := by
        linarith
      refine Int.le_floor.mpr ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      rw [le_div_iff₀ hk_pos]
      have hr : (k : ℝ) * (r_v : ℝ) ≤ (ordPlace v (f₁.coeff (4 - k)) : ℝ) := by exact_mod_cast hkr
      linarith
    have hgv_discr_eq : g_v.discr = (a_v⁻¹) ^ 12 * Δ₁ := by
      dsimp only [g_v, Δ₁]
      rw [affineScalePoly_discr hf₁_mon hf₁_sep (by rw [hf₁_deg]; omega) ha_v b_v, hf₁_deg]
    have hgv_discr_ne : g_v.discr ≠ 0 := by
      rw [hgv_discr_eq]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha_v)) hΔ₁
    have hord_gv_discr : ordPlace v g_v.discr = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v hgv_discr_ne).mp hg_discr
    rw [hgv_discr_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero ha_v)) hΔ₁,
      ordPlace_pow v (inv_ne_zero ha_v) 12, hord_av_inv] at hord_gv_discr
    have hrel : ordPlace v Δ₁ = 12 * r_v := by push_cast at hord_gv_discr; linarith
    linarith [Int.mul_le_mul_of_nonneg_left hrv_le_m (show (0 : ℤ) ≤ 12 by omega)]
  have hm_inside_Sbad :
      ∀ v : FinitePlace K,
        12 * (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k)) := by
    intro v
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    obtain ⟨k_v, hkv_T, hkv_eq⟩ :=
      Finset.exists_mem_eq_inf' hT_ne fun k =>
        ⌊(ordPlace v (f₁.coeff (4 - k)) : ℝ) / (k : ℝ)⌋
    have hkv_Icc : k_v ∈ Finset.Icc 2 4 := (Finset.mem_filter.mp hkv_T).1
    have hkv_ge2 : 2 ≤ k_v := (Finset.mem_Icc.mp hkv_Icc).1
    have hkv_rpos : (0 : ℝ) < (k_v : ℝ) := by exact_mod_cast (show 0 < k_v by omega)
    have hkv_ge1 : (1 : ℝ) ≤ (k_v : ℝ) := by exact_mod_cast (show 1 ≤ k_v by omega)
    have hck_ne : f₁.coeff (4 - k_v) ≠ 0 := (Finset.mem_filter.mp hkv_T).2
    let J_kv : K := projectiveRootInvariant f₁ k_v
    have hJ_eq : (f₁.coeff (4 - k_v)) ^ 12 = Δ₁ ^ k_v * J_kv := by
      dsimp only [J_kv, projectiveRootInvariant, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_v hΔ₁)]
    have hJ_ne : J_kv ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hJ_eq; exact pow_ne_zero 12 hck_ne hJ_eq
    have hord_id :
        (12 : ℤ) * ordPlace v (f₁.coeff (4 - k_v)) =
          (k_v : ℤ) * ordPlace v Δ₁ + ordPlace v J_kv := by
      have h1 := congrArg (ordPlace v) hJ_eq
      rwa [ordPlace_pow v hck_ne 12, ordPlace_mul v (pow_ne_zero k_v hΔ₁) hJ_ne,
        ordPlace_pow v hΔ₁ k_v] at h1
    have hfloor_gt :
        (ordPlace v (f₁.coeff (4 - k_v)) : ℝ) / (k_v : ℝ) - 1 < (m_exp v : ℝ) := by
      have hm_eq : m_exp v = ⌊(ordPlace v (f₁.coeff (4 - k_v)) : ℝ) / (k_v : ℝ)⌋ := hkv_eq
      rw [hm_eq]; exact Int.sub_one_lt_floor _
    have hneg_m_le :
        12 * ((-m_exp v : ℤ) : ℝ) ≤
          -(ordPlace v Δ₁ : ℝ) + 12 + ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
      have hord_real :
          (12 : ℝ) * (ordPlace v (f₁.coeff (4 - k_v)) : ℝ) =
            (k_v : ℝ) * (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) := by
        exact_mod_cast hord_id
      have hm_mul := mul_lt_mul_of_pos_left hfloor_gt (by norm_num : (0 : ℝ) < 12)
      have hsimpl :
          12 * ((ordPlace v (f₁.coeff (4 - k_v)) : ℝ) / (k_v : ℝ) - 1) =
            (12 * (ordPlace v (f₁.coeff (4 - k_v)) : ℝ)) / (k_v : ℝ) - 12 := by
        field_simp [hkv_rpos.ne']
      rw [hsimpl] at hm_mul
      have h2 :
          (12 * (ordPlace v (f₁.coeff (4 - k_v)) : ℝ)) / (k_v : ℝ) =
            (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) / (k_v : ℝ) := by
        rw [hord_real, add_div, mul_div_cancel_left₀ _ hkv_rpos.ne']
      have h3 :
          -(ordPlace v J_kv : ℝ) / (k_v : ℝ) ≤
            ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
        have hmax_nn : (0 : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          exact_mod_cast le_max_left (0 : ℤ) (-ordPlace v J_kv)
        have hle_max : -(ordPlace v J_kv : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          have : (-ordPlace v J_kv : ℤ) ≤ max (0 : ℤ) (-ordPlace v J_kv) := le_max_right _ _
          exact_mod_cast this
        rw [div_le_iff₀ hkv_rpos]; nlinarith
      rw [neg_div] at h3
      have hcast_neg : ((-m_exp v : ℤ) : ℝ) = -(m_exp v : ℝ) := Int.cast_neg (m_exp v)
      rw [hcast_neg]
      linarith
    have hmul_log := mul_le_mul_of_nonneg_right hneg_m_le hlog_nn
    have hpos_kv := max_zero_neg_ordPlace_mul_log_eq_posLog v hJ_ne
    have hle_sum :
        Real.posLog (v J_kv) ≤
          ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (v (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkv_Icc
    linarith
  let 𝔘 : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ∏ v ∈ S_supp, (primeUnitIdeal v) ^ (-m_exp v)
  let L_norm : ℝ :=
    ∑ v ∈ S_supp, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hL_norm_bound :
      12 * L_norm ≤
        -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          12 * ((d : ℝ) * siegelLogConductor S_bad) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 4,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    let extra : FinitePlace K → ℝ := fun v =>
      if v ∈ S_bad then
        12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
          ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k))
      else 0
    have hper_v :
        ∀ v ∈ S_supp,
          12 * (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
            -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
              extra v := by
      intro v _
      dsimp only [extra]
      by_cases hv : v ∈ S_bad
      · simp only [hv, ↓reduceIte]; simpa only [add_assoc] using hm_inside_Sbad v
      · simp only [hv, ↓reduceIte, add_zero]
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Real.log_nonneg
            (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
        have h1 : ((-12 * m_exp v : ℤ) : ℝ) ≤ (-ordPlace v Δ₁ : ℝ) := by
          exact_mod_cast hm_outside_Sbad v hv
        have hm := mul_le_mul_of_nonneg_right h1 hlog_nn
        push_cast at hm ⊢; linarith
    have hsplit_sum :
        12 * L_norm ≤
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            (∑ v ∈ S_bad,
              (12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k)))) := by
      dsimp only [L_norm]
      rw [Finset.mul_sum]
      have hsum1 := (Finset.sum_le_sum hper_v).trans_eq Finset.sum_add_distrib
      have hsub_bad : S_bad ⊆ S_supp :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hextra_eq :
          (∑ v ∈ S_supp, extra v) =
            ∑ v ∈ S_bad,
              (12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k))) := by
        rw [← Finset.sum_subset hsub_bad (fun v _ hv => by simp [extra, hv])]
        refine Finset.sum_congr rfl fun v hv => by simp [extra, hv]
      rwa [hextra_eq] at hsum1
    have hpf_Δ₁ :
        (∑ v ∈ S_supp,
            (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) := by
      have hpf := NumberField.prod_abs_eq_one hΔ₁
      have hsub_Δ : sUnitSupport Δ₁ hΔ₁ ⊆ S_supp :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsupp : (fun v : FinitePlace K => v Δ₁).mulSupport ⊆ (S_supp : Set (FinitePlace K)) :=
        fun v hv => Finset.mem_coe.mpr (hsub_Δ ((mem_sUnitSupport_iff hΔ₁ v).mpr hv))
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
      have hw_pos : ∀ w : InfinitePlace K, 0 < w Δ₁ := fun w => InfinitePlace.pos_iff.mpr hΔ₁
      have hv_pos : ∀ v : FinitePlace K, 0 < v Δ₁ := fun v => FinitePlace.pos_iff.mpr hΔ₁
      have hlog := congrArg Real.log hpf
      rw [Real.log_one,
        Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
          (Finset.prod_pos fun v _ => hv_pos v).ne',
        Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
        Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
      have hfin_rw :
          (∑ v ∈ S_supp, Real.log (v Δ₁)) =
            -∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hΔ₁, Real.log_zpow]
        push_cast; ring
      have hinf_rw :
          (∑ w : InfinitePlace K, Real.log (w Δ₁ ^ w.mult)) =
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) :=
        Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      rw [hinf_rw, hfin_rw] at hlog
      linarith
    have hneg_sum :
        (∑ v ∈ S_supp,
            -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) := by
      have h1 :
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            -(∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hpf_Δ₁]
    have hcond_Sbad :
        (∑ v ∈ S_bad, 12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          12 * ((d : ℝ) * siegelLogConductor S_bad) := by
      rw [← Finset.mul_sum]; congr 1
      unfold siegelLogConductor; rw [mul_div_cancel₀ _ hd_rpos.ne']
    have hJ_fin_sum :
        (∑ v ∈ S_bad,
            ∑ k ∈ Finset.Icc 2 4, Real.posLog (v (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 4,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (sum_posLog_finitePlace_le_logHeight₁ S_bad _).trans
        (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    rw [Finset.sum_add_distrib, hneg_sum, hcond_Sbad] at hsplit_sum
    linarith
  let M_arch : InfinitePlace K → ℝ := fun w =>
    T_nz.sup' hT_ne fun k => (w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ))
  have hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w := by
    intro w
    obtain ⟨k₀, hk₀⟩ := hT_ne
    exact lt_of_lt_of_le
      (Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr (Finset.mem_filter.mp hk₀).2) _)
      (Finset.le_sup' (fun k => (w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ))) hk₀)
  have hM_coeff :
      ∀ (w : InfinitePlace K) {k : ℕ}, k ∈ Finset.Icc 2 4 →
        w (f₁.coeff (4 - k)) ≤ (M_arch w) ^ k := by
    intro w k hk
    by_cases hck : f₁.coeff (4 - k) = 0
    · rw [hck, map_zero]; exact pow_nonneg (hM_pos w).le _
    · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk, hck⟩
      have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have h1 : (w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ)) ≤ M_arch w :=
        Finset.le_sup' (fun j => (w (f₁.coeff (4 - j))) ^ (1 / (j : ℝ))) hk_T
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg w _) _) h1 k
      have h3 : (((w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ))) ^ k) = w (f₁.coeff (4 - k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _),
          one_div_mul_cancel hk_ne, Real.rpow_one]
      rwa [h3] at h2
  have hM_log_bound :
      ∀ w : InfinitePlace K,
        12 * Real.log (M_arch w) ≤
          Real.log (w Δ₁) +
            ∑ k ∈ Finset.Icc 2 4, Real.posLog (w (projectiveRootInvariant f₁ k)) := by
    intro w
    obtain ⟨k_w, hkw_T, hkw_eq⟩ :=
      Finset.exists_mem_eq_sup' hT_ne (fun k => (w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ)))
    have hkw_Icc : k_w ∈ Finset.Icc 2 4 := (Finset.mem_filter.mp hkw_T).1
    have hkw_ge2 : 2 ≤ k_w := (Finset.mem_Icc.mp hkw_Icc).1
    have hkw_rpos : (0 : ℝ) < (k_w : ℝ) := by exact_mod_cast (show 0 < k_w by omega)
    have hkw_ge1 : (1 : ℝ) ≤ (k_w : ℝ) := by exact_mod_cast (show 1 ≤ k_w by omega)
    have hck_ne : f₁.coeff (4 - k_w) ≠ 0 := (Finset.mem_filter.mp hkw_T).2
    have hw_ck_pos : 0 < w (f₁.coeff (4 - k_w)) := InfinitePlace.pos_iff.mpr hck_ne
    have hw_Δ_pos : 0 < w Δ₁ := InfinitePlace.pos_iff.mpr hΔ₁
    let J_kw : K := projectiveRootInvariant f₁ k_w
    have hJ_eq : (f₁.coeff (4 - k_w)) ^ 12 = Δ₁ ^ k_w * J_kw := by
      dsimp only [J_kw, projectiveRootInvariant, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_w hΔ₁)]
    have hJ_ne : J_kw ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hJ_eq; exact pow_ne_zero 12 hck_ne hJ_eq
    have hw_J_pos : 0 < w J_kw := InfinitePlace.pos_iff.mpr hJ_ne
    have hlog_M :
        12 * Real.log (M_arch w) =
          (12 * Real.log (w (f₁.coeff (4 - k_w)))) / (k_w : ℝ) := by
      change 12 * Real.log (T_nz.sup' hT_ne fun k => (w (f₁.coeff (4 - k))) ^ (1 / (k : ℝ))) = _
      rw [hkw_eq, Real.log_rpow hw_ck_pos]
      field_simp [hkw_rpos.ne']
    have hlog_id :
        12 * Real.log (w (f₁.coeff (4 - k_w))) =
          (k_w : ℝ) * Real.log (w Δ₁) + Real.log (w J_kw) := by
      have hw_id : (w (f₁.coeff (4 - k_w))) ^ 12 = (w Δ₁) ^ k_w * w J_kw := by
        rw [← map_pow, hJ_eq, map_mul, map_pow]
      have hl := congrArg Real.log hw_id
      rwa [Real.log_pow, Real.log_mul (pow_pos hw_Δ_pos k_w).ne' hw_J_pos.ne',
        Real.log_pow] at hl
    rw [hlog_M, hlog_id, add_div, mul_div_cancel_left₀ _ hkw_rpos.ne']
    have hJ_le_posLog : Real.log (w J_kw) / (k_w : ℝ) ≤ Real.posLog (w J_kw) := by
      have h1 : Real.log (w J_kw) ≤ Real.posLog (w J_kw) := le_max_right 0 (Real.log (w J_kw))
      have h2 : 0 ≤ Real.posLog (w J_kw) := Real.posLog_nonneg
      rw [div_le_iff₀ hkw_rpos]; nlinarith
    have hle_sum :
        Real.posLog (w J_kw) ≤
          ∑ k ∈ Finset.Icc 2 4, Real.posLog (w (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (w (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkw_Icc
    linarith
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
  have hS_M_bound :
      12 * S_M ≤
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 4,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    have h1 :
        12 * S_M = ∑ w : InfinitePlace K, (w.mult : ℝ) * (12 * Real.log (M_arch w)) := by
      dsimp only [S_M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (12 * Real.log (M_arch w))) ≤
          ∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 4, Real.posLog (w (projectiveRootInvariant f₁ k))) :=
      Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hM_log_bound w) (Nat.cast_nonneg _)
    have h3 :
        (∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 4, Real.posLog (w (projectiveRootInvariant f₁ k)))) =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
            ∑ k ∈ Finset.Icc 2 4,
              ∑ w : InfinitePlace K,
                (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k)) := by
      simp_rw [mul_add]; rw [Finset.sum_add_distrib]; congr 1
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hJ_inf_sum :
        (∑ k ∈ Finset.Icc 2 4,
            ∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 4,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hLH := NumberField.logHeight₁_eq (projectiveRootInvariant f₁ k)
      have hfin_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
        finsum_nonneg fun _ => Real.posLog_nonneg
      have hle :
          (∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
            Height.logHeight₁ (projectiveRootInvariant f₁ k) := by linarith
      exact hle.trans (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    linarith
  let B_scale : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      (L_norm + S_M) / (d : ℝ)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  let rad_nn : InfinitePlace K → ℝ≥0 := fun w => ⟨rad_real w, (Real.exp_pos _).le⟩
  have hrad_prod :
      (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
        (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => by dsimp only [rad_real]; rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    have hsum_lin :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
          (d : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hexp : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) =
            (w.mult : ℝ) * B_scale - (w.mult : ℝ) * Real.log (M_arch w) := fun _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      change (d : ℝ) * B_scale - S_M = _
      dsimp only [B_scale]; field_simp [hd_rpos.ne']; ring
    rw [hsum_lin, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((d : ℝ) * Real.log 3) = (3 : ℝ) ^ d := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
    rw [h3, hD, absNorm_prod_primeUnitIdeal_zpow]
  have hmink_lt :
      mixedEmbedding.minkowskiBound K 𝔘 < volume (mixedEmbedding.convexBodyLT K rad_nn) := by
    have hId_pos : 0 < ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]; exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K 𝔘 ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = d :=
        mixedEmbedding.finrank K
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ d) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [hsq, hpow2]; gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1; ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K rad_nn) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; exact hrad_prod
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by gcongr
    have h2lt3 : (2 : ℝ) ^ d < (3 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hd_pos.ne'
    have hstrict :
        (2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) <
          (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  obtain ⟨u, hu_mem, hu_ne, hu_arch⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K 𝔘 hmink_lt
  let f_u : K[X] := affineScalePoly f₁ (u⁻¹) 0
  have hfu_mon : f_u.Monic := affineScalePoly_monic hf₁_mon (inv_ne_zero hu_ne) 0
  have hfu_deg : f_u.natDegree = 4 := by
    dsimp only [f_u]; rw [affineScalePoly_natDegree f₁ (inv_ne_zero hu_ne) 0, hf₁_deg]
  have hfu_coeff : ∀ k ≤ 4, f_u.coeff (4 - k) = u ^ k * f₁.coeff (4 - k) := by
    intro k hk_le4
    dsimp only [f_u, affineScalePoly]
    rw [hf₁_deg, inv_inv, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
      hcomp_scale_coeff f₁ (u⁻¹) (4 - k)]
    have hsplit : u ^ 4 = u ^ k * u ^ (4 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le4]
    rw [hsplit, mul_comm (f₁.coeff (4 - k)), mul_assoc (u ^ k),
      ← mul_assoc (u ^ (4 - k)), ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
  have hord_u : ∀ v : FinitePlace K, -m_exp v ≤ ordPlace v u := by
    intro v
    have hle_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ u ≤ 𝔘.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hu_mem
    have hcnt := FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu_ne) hle_sp
    rw [count_prod_primeUnitIdeal_zpow] at hcnt
    change (if v ∈ S_supp then -m_exp v else 0) ≤ ordPlace v u at hcnt
    by_cases hv : v ∈ S_supp
    · simpa [hv] using hcnt
    · simp only [hv, ↓reduceIte] at hcnt
      rw [hm_zero_outside v hv, neg_zero]; exact hcnt
  have hfu_fin : ∀ (i : ℕ) (v : FinitePlace K), v (f_u.coeff i) ≤ 1 := by
    intro i v
    by_cases hgt : 4 < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hfu_deg.trans_lt hgt), map_zero]
      exact zero_le_one
    · by_cases hi4 : i = 4
      · subst hi4
        have hlc : f_u.coeff 4 = 1 := by
          have := hfu_mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hfu_deg] at this
        rw [hlc, map_one]
      · by_cases hi3 : i = 3
        · subst hi3
          have hsub0 : f_u.coeff 3 = 0 := by
            have := hfu_coeff 1 (by omega)
            simpa [hf₁_sub] using this
          rw [hsub0, map_zero]; exact zero_le_one
        · let k : ℕ := 4 - i
          have hk_Icc : k ∈ Finset.Icc 2 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hi_eq : i = 4 - k := by omega
          rw [hi_eq, hfu_coeff k (by omega)]
          by_cases hck : f₁.coeff (4 - k) = 0
          · rw [hck, mul_zero, map_zero]; exact zero_le_one
          · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk_Icc, hck⟩
            have hprod_ne : u ^ k * f₁.coeff (4 - k) ≠ 0 :=
              mul_ne_zero (pow_ne_zero k hu_ne) hck
            rw [finitePlace_le_one_iff_ordPlace_nonneg v hprod_ne,
              ordPlace_mul v (pow_ne_zero k hu_ne) hck, ordPlace_pow v hu_ne k]
            have h1 := hm_le_ord v hk_T
            have h2 := Int.mul_le_mul_of_nonneg_left (hord_u v) (Nat.cast_nonneg k)
            linarith
  let B_upper : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      siegelLogConductor S_eff + Real.log 2 +
      (1 / 6 : ℝ) *
        ∑ k ∈ Finset.Icc 2 4,
          absoluteLogHeight (projectiveRootInvariant f₁ k)
  have hB_upper_nn : 0 ≤ B_upper := by
    have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hlD : 0 ≤ Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) :=
      div_nonneg (Real.log_nonneg hdiscr_ge1) (by positivity)
    have hcond_nn : 0 ≤ siegelLogConductor S_eff := by
      unfold siegelLogConductor
      refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) hd_rpos.le
      exact Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hsum_nn :
        0 ≤ (1 / 6 : ℝ) *
            ∑ k ∈ Finset.Icc 2 4, absoluteLogHeight (projectiveRootInvariant f₁ k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _)
    dsimp only [B_upper]
    linarith
  have hB_scale_le : B_scale ≤ B_upper := by
    have hsum_LS :
        12 * (L_norm + S_M) ≤
          12 * ((d : ℝ) * siegelLogConductor S_bad) +
            2 * (d : ℝ) * ∑ k ∈ Finset.Icc 2 4,
              absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      linarith
    have hdiv_LS :
        (L_norm + S_M) / (d : ℝ) ≤
          siegelLogConductor S_bad +
            (1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 2 4,
              absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [div_le_iff₀ hd_rpos]
      nlinarith
    have hcond_le : siegelLogConductor S_bad ≤ siegelLogConductor S_eff + Real.log 2 := by
      have h1 := TruthMines.HyperellipticEffectiveShafarevich.siegelLogConductor_union_le
        S_eff (sUnitSupport (2 : K) two_ne_zero)
      have h2 := siegelLogConductor_sUnitSupport_natCast_le (K := K) (m := 2) (by norm_num)
      norm_num at h2
      dsimp only [S_bad]
      linarith
    dsimp only [B_scale, B_upper]
    linarith
  let B_top : ℝ := 4 * B_upper
  have hB_top_nn : 0 ≤ B_top := mul_nonneg (by norm_num) hB_upper_nn
  have hrm_prod : ∀ w : InfinitePlace K, rad_real w * M_arch w = Real.exp B_scale := by
    intro w
    dsimp only [rad_real]
    rw [Real.exp_sub, Real.exp_log (hM_pos w), div_mul_cancel₀ _ (hM_pos w).ne']
  refine ⟨u, hu_ne, hfu_fin, fun i => ?_⟩
  change absoluteLogHeight (f_u.coeff i) ≤ B_top
  by_cases hgt : 4 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hfu_deg.trans_lt hgt),
      absoluteLogHeight_zero]
    exact hB_top_nn
  · by_cases hi4 : i = 4
    · subst hi4
      have hlc : f_u.coeff 4 = 1 := by
        have := hfu_mon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hfu_deg] at this
      rw [hlc, absoluteLogHeight_one]
      exact hB_top_nn
    · by_cases hi3 : i = 3
      · subst hi3
        have hsub0 : f_u.coeff 3 = 0 := by
          have := hfu_coeff 1 (by omega)
          simpa [hf₁_sub] using this
        rw [hsub0, absoluteLogHeight_zero]
        exact hB_top_nn
      · let k : ℕ := 4 - i
        have hk_Icc : k ∈ Finset.Icc 2 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast (Finset.mem_Icc.mp hk_Icc).2
        have hi_eq : i = 4 - k := by omega
        refine absoluteLogHeight_le_of_forall_finitePlace_le_one (hfu_fin i) hB_top_nn fun w => ?_
        rw [hi_eq, hfu_coeff k (by omega), map_mul, map_pow]
        have hwu : (w u) ^ k ≤ (rad_real w) ^ k :=
          pow_le_pow_left₀ (apply_nonneg w u) (hu_arch w).le k
        have h1 : (w u) ^ k * w (f₁.coeff (4 - k)) ≤
            (rad_real w) ^ k * (M_arch w) ^ k :=
          mul_le_mul hwu (hM_coeff w hk_Icc) (apply_nonneg w _)
            (pow_nonneg (Real.exp_pos _).le _)
        have h2 : (rad_real w) ^ k * (M_arch w) ^ k = Real.exp ((k : ℝ) * B_scale) := by
          rw [← mul_pow, hrm_prod w, ← Real.exp_nat_mul]
        have h3 : (k : ℝ) * B_scale ≤ B_top := by
          have ha : (k : ℝ) * B_scale ≤ (k : ℝ) * B_upper :=
            mul_le_mul_of_nonneg_left hB_scale_le (Nat.cast_nonneg _)
          have hb : (k : ℝ) * B_upper ≤ 4 * B_upper :=
            mul_le_mul_of_nonneg_right hk_le4 hB_upper_nn
          exact ha.trans hb
        exact (h1.trans_eq h2).trans (Real.exp_le_exp.mpr h3)

/-! ## Section 4: Effective Petsche Theorem 1 & Intrinsic Minimal Critical Discriminant Bound -/

namespace PetscheCubicMap

private lemma absoluteLogHeight_add_le_two {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x + y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  have hs := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin 2)) ![x, y]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  linarith

lemma absoluteLogHeight_critDiscr_le_of_centered
    {K : Type*} [Field K] [NumberField K] {lam : K}
    {ψ : PetscheCubicMap K lam} (ha₂ : ψ.a₂ = 0) (hb₁ : ψ.b₁ = 0)
    {H : ℝ} (hH : 0 ≤ H)
    (hlam_ht : absoluteLogHeight lam ≤ H)
    (ha₁_ht : absoluteLogHeight ψ.a₁ ≤ H)
    (ha₀_ht : absoluteLogHeight ψ.a₀ ≤ H)
    (hb₀_ht : absoluteLogHeight ψ.b₀ ≤ H) :
    absoluteLogHeight ψ.critDiscr ≤
      35280 * (Real.log 48 + 3 * H) + Real.log 5040 := by
  let W : K[X] := ψ.wronskianPoly
  have hW_deg : W.natDegree = 4 := ψ.wronskianPoly_natDegree
  let H_W : ℝ := Real.log 12 + 3 * H
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hl12 : 0 ≤ Real.log (12 : ℝ) := Real.log_nonneg (by norm_num)
  have hl48 : 0 ≤ Real.log (48 : ℝ) := Real.log_nonneg (by norm_num)
  have hl2_le12 : Real.log (2 : ℝ) ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
  have hl6_le12 : Real.log (2 : ℝ) + Real.log 3 ≤ Real.log 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hl12_4_48 : Real.log (12 : ℝ) + Real.log 4 = Real.log 48 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hHW_nn : 0 ≤ H_W := by dsimp only [H_W]; linarith
  have hW_coeff : ∀ k : ℕ, absoluteLogHeight (W.coeff k) ≤ H_W := by
    intro k
    dsimp only [W]
    rw [ψ.wronskianPoly_eq, ha₂, hb₁]
    rcases k with _ | _ | _ | _ | _ | k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      have hm := absoluteLogHeight_mul_le ψ.a₁ ψ.b₀
      dsimp only [H_W]; linarith
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      have hrew : -(2 * lam * ψ.a₀) = -((2 : K) * (lam * ψ.a₀)) := by ring
      rw [hrew, absoluteLogHeight_neg]
      have hm1 := absoluteLogHeight_mul_le (2 : K) (lam * ψ.a₀)
      have hm2 := absoluteLogHeight_mul_le lam ψ.a₀
      have hn2 : absoluteLogHeight (2 : K) ≤ Real.log 2 := by
        simpa using absoluteLogHeight_natCast_le (K := K) 2
      dsimp only [H_W]; linarith
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      have hrew : 3 * ψ.b₀ - lam * ψ.a₁ = (3 : K) * ψ.b₀ + (-(lam * ψ.a₁)) := by ring
      rw [hrew]
      have ha := absoluteLogHeight_add_le_two ((3 : K) * ψ.b₀) (-(lam * ψ.a₁))
      rw [absoluteLogHeight_neg] at ha
      have hm1 := absoluteLogHeight_mul_le (3 : K) ψ.b₀
      have hm2 := absoluteLogHeight_mul_le lam ψ.a₁
      have hn3 : absoluteLogHeight (3 : K) ≤ Real.log 3 := by
        simpa using absoluteLogHeight_natCast_le (K := K) 3
      dsimp only [H_W]; linarith
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      rw [absoluteLogHeight_zero]; exact hHW_nn
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      dsimp only [H_W]; linarith
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      rw [absoluteLogHeight_zero]; exact hHW_nn
  let H_entry : ℝ := Real.log 48 + 3 * H
  have hHE_nn : 0 ≤ H_entry := by dsimp only [H_entry]; linarith
  have hdW_coeff : ∀ k : ℕ, absoluteLogHeight (W.derivative.coeff k) ≤ H_entry := by
    intro k
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    by_cases hk4 : 4 ≤ k
    · have h0 : W.coeff (k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul, absoluteLogHeight_zero]
      exact hHE_nn
    · have hm := absoluteLogHeight_mul_le (W.coeff (k + 1)) ((k + 1 : ℕ) : K)
      have hwk := hW_coeff (k + 1)
      have hnk1 := absoluteLogHeight_natCast_le (K := K) (k + 1)
      have hnk2 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log 4 :=
        Real.log_le_log (by exact_mod_cast (show 0 < k + 1 by omega))
          (by exact_mod_cast (show k + 1 ≤ 4 by omega))
      dsimp only [H_entry, H_W] at *
      linarith
  have hsylv_aux : ∀ (f g : K[X]) (m n : ℕ),
      (∀ k, absoluteLogHeight (f.coeff k) ≤ H_entry) →
      (∀ k, absoluteLogHeight (g.coeff k) ≤ H_entry) →
      ∀ i j : Fin (m + n), absoluteLogHeight (Polynomial.sylvester f g m n i j) ≤ H_entry := by
    intro f g m n hf hg i j
    dsimp only [Polynomial.sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [absoluteLogHeight_zero]; exact hHE_nn
    | right j₂ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [absoluteLogHeight_zero]; exact hHE_nn
  have hsylv : ∀ i j : Fin (W.natDegree - 1 + W.natDegree),
      absoluteLogHeight (W.sylvesterDeriv i j) ≤ H_entry := by
    intro i j
    unfold Polynomial.sylvesterDeriv
    by_cases hn : W.natDegree = 0
    · simp [hn, absoluteLogHeight_zero, hHE_nn]
    · simp only [hn, ↓reduceDIte, Matrix.updateRow_apply]
      split_ifs with h1 h2 h3
      · rw [absoluteLogHeight_one]; exact hHE_nn
      · rw [hW_deg]
        have hn4 := absoluteLogHeight_natCast_le (K := K) 4
        have h4log : Real.log ((4 : ℕ) : ℝ) = Real.log 4 := by norm_num
        rw [h4log] at hn4
        dsimp only [H_entry]
        linarith
      · rw [absoluteLogHeight_zero]; exact hHE_nn
      · exact hsylv_aux W.derivative W (W.natDegree - 1) W.natDegree hdW_coeff
          (fun k => (hW_coeff k).trans (by dsimp only [H_W, H_entry]; linarith)) i j
  change absoluteLogHeight W.discr ≤ _
  unfold Polynomial.discr
  have hsign : (-1 : K) ^ (W.natDegree * (W.natDegree - 1) / 2) = 1 := by
    rw [hW_deg]; norm_num
  rw [hsign, mul_one]
  have hdet := absoluteLogHeight_det_le W.sylvesterDeriv hHE_nn hsylv
  have hm7 : W.natDegree - 1 + W.natDegree = 7 := by rw [hW_deg]
  have hfac7 : ((W.natDegree - 1 + W.natDegree).factorial : ℝ) = 5040 := by
    rw [hm7]; norm_num
  have hcast7 : ((W.natDegree - 1 + W.natDegree : ℕ) : ℝ) = 7 := by
    rw [hm7]; norm_num
  rw [hfac7, hcast7] at hdet
  linarith

lemma petscheLogMinCritDiscr_le_height_of_nonpolar_integral
    {K : Type*} [Field K] [NumberField K] {lam : K}
    {φ ψ : PetscheCubicMap K lam} (hiso : AutInfIsom φ ψ)
    (hint : ∀ v : FinitePlace K, v lam ≤ 1 → ψ.IsIntegralAtPlace v) :
    φ.petscheLogMinCritDiscr ≤ absoluteLogHeight ψ.critDiscr := by
  rcases hiso with ⟨σ, rfl⟩
  let Δ : K := (σ • φ).critDiscr
  have hΔ_ne : Δ ≠ 0 := (σ • φ).critDiscr_ne_zero
  have hΔ_inv_ne : Δ⁻¹ ≠ 0 := inv_ne_zero hΔ_ne
  have hper_v :
      ∀ v ∈ φ.petscheCritSepBadPlaces,
        (φ.petscheLocalMinCritDiscrOrd v : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          Real.posLog (v (Δ⁻¹)) := by
    intro v hv
    have hv_lam : v lam ≤ 1 :=
      (notMem_petschePolarPlaces_iff φ.hlam v).mp ((φ.mem_petscheCritSepBadPlaces_iff v).mp hv).1
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hord_le := φ.petscheLocalMinCritDiscrOrd_le_of_integral (hint v hv_lam)
    have hord_inv : ordPlace v (Δ⁻¹) = -ordPlace v Δ := by
      have hm := ordPlace_mul v hΔ_ne hΔ_inv_ne
      rw [mul_inv_cancel₀ hΔ_ne,
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at hm
      omega
    have hle_max : (φ.petscheLocalMinCritDiscrOrd v : ℤ) ≤ max 0 (-ordPlace v (Δ⁻¹)) := by
      rw [hord_inv, neg_neg]
      exact hord_le.trans (le_max_right 0 (ordPlace v Δ))
    have hreal : (φ.petscheLocalMinCritDiscrOrd v : ℝ) ≤
        ((max (0 : ℤ) (-ordPlace v (Δ⁻¹)) : ℤ) : ℝ) := by
      exact_mod_cast hle_max
    exact (mul_le_mul_of_nonneg_right hreal hlog_nn).trans_eq
      (max_zero_neg_ordPlace_mul_log_eq_posLog v hΔ_inv_ne)
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold petscheLogMinCritDiscr
  rw [div_le_iff₀ hd_pos]
  calc
    (∑ v ∈ φ.petscheCritSepBadPlaces,
        (φ.petscheLocalMinCritDiscrOrd v : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      ≤ ∑ v ∈ φ.petscheCritSepBadPlaces, Real.posLog (v (Δ⁻¹)) :=
        Finset.sum_le_sum hper_v
    _ ≤ Height.logHeight₁ (Δ⁻¹) :=
        sum_posLog_finitePlace_le_logHeight₁ φ.petscheCritSepBadPlaces (Δ⁻¹)
    _ = (Module.finrank ℚ K : ℝ) * absoluteLogHeight (Δ⁻¹) :=
        logHeight₁_eq_finrank_mul_absoluteLogHeight (Δ⁻¹)
    _ = absoluteLogHeight Δ * (Module.finrank ℚ K : ℝ) := by
        rw [absoluteLogHeight_inv, mul_comm]

/-- Injective 5-tuple coordinate embedding of `PetscheCubicMap K lam` into `Fin 5 → K`. -/
def coordVec {K : Type*} [Field K] {lam : K} (φ : PetscheCubicMap K lam) : Fin 5 → K :=
  ![φ.a₂, φ.a₁, φ.a₀, φ.b₁, φ.b₀]

lemma coordVec_injective {K : Type*} [Field K] {lam : K} :
    Function.Injective (coordVec (K := K) (lam := lam)) := by
  intro φ ψ h
  exact PetscheCubicMap.ext
    (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3) (congrFun h 4)

end PetscheCubicMap

private lemma petsche_multiset_map_prod_of_nodup {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨ha_not, ht_nodup⟩ := Multiset.nodup_cons.mp hs
    have ha_not_fin : a ∉ t.toFinset := by simpa using ha_not
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert ha_not_fin, ih ht_nodup]

private lemma petsche_prod_X_sub_C_monic_deg_subleading {G ι : Type*} [Field G]
    (T : Finset ι) (g : ι → G) :
    (∏ x ∈ T, (X - C (g x) : G[X])).Monic ∧
      (∏ x ∈ T, (X - C (g x) : G[X])).natDegree = T.card ∧
      (1 ≤ T.card →
        (∏ x ∈ T, (X - C (g x) : G[X])).coeff (T.card - 1) = -∑ x ∈ T, g x) := by
  induction T using Finset.cons_induction with
  | empty =>
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · rw [Finset.prod_empty]; exact Polynomial.monic_one
    · rw [Finset.prod_empty, Finset.card_empty, Polynomial.natDegree_one]
  | cons a U ha ih =>
    obtain ⟨hmonU, hdegU, hsubU⟩ := ih
    have hmon : (∏ x ∈ Finset.cons a U ha, (X - C (g x) : G[X])).Monic := by
      rw [Finset.prod_cons]
      exact (Polynomial.monic_X_sub_C (g a)).mul hmonU
    have hdeg :
        (∏ x ∈ Finset.cons a U ha, (X - C (g x) : G[X])).natDegree =
          (Finset.cons a U ha).card := by
      rw [Finset.prod_cons, Finset.card_cons,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmonU.ne_zero,
        Polynomial.natDegree_X_sub_C, hdegU, Nat.add_comm]
    refine ⟨hmon, hdeg, fun _ => ?_⟩
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, Nat.add_sub_cancel]
    by_cases hU0 : U.card = 0
    · have hU_emp : U = ∅ := Finset.card_eq_zero.mp hU0
      subst hU_emp
      simp
    · have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
      set P_U := ∏ x ∈ U, (X - C (g x) : G[X])
      have hlc_U : P_U.coeff U.card = 1 := by
        have := hmonU.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdegU] at this
      have hX_coeff : (X * P_U).coeff U.card = P_U.coeff (U.card - 1) := by
        have hpos : U.card = (U.card - 1) + 1 := (Nat.sub_add_cancel hU1).symm
        conv_lhs => rw [hpos, mul_comm X P_U, Polynomial.coeff_mul_X]
      rw [sub_mul, Polynomial.coeff_sub, hX_coeff, Polynomial.coeff_C_mul, hlc_U, mul_one,
        hsubU hU1]
      ring

private lemma petsche_coeff_prod_X_sub_C_height_le {G ι : Type*} [Field G] [NumberField G]
    (T : Finset ι) (g : ι → G) {B : ℝ} (hB_nn : 0 ≤ B)
    (hg : ∀ x ∈ T, absoluteLogHeight (g x) ≤ B) :
    ∀ i : ℕ,
      absoluteLogHeight ((∏ x ∈ T, (X - C (g x) : G[X])).coeff i) ≤
        ((3 : ℝ) ^ T.card - 1) * (Real.log 2 + B) := by
  induction T using Finset.cons_induction with
  | empty =>
    intro i
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self, zero_mul, Polynomial.coeff_one]
    split_ifs
    · rw [absoluteLogHeight_one]
    · rw [absoluteLogHeight_zero]
  | cons a U ha ih =>
    intro i
    rw [Finset.prod_cons, Finset.card_cons]
    set P_U := ∏ x ∈ U, (X - C (g x) : G[X])
    have ihU :
        ∀ j : ℕ, absoluteLogHeight (P_U.coeff j) ≤ ((3 : ℝ) ^ U.card - 1) * (Real.log 2 + B) :=
      ih fun x hx => hg x (Finset.mem_cons_of_mem hx)
    have hX_le :
        absoluteLogHeight ((X * P_U).coeff i) ≤ ((3 : ℝ) ^ U.card - 1) * (Real.log 2 + B) := by
      cases i with
      | zero =>
        rw [mul_comm, Polynomial.coeff_mul_X_zero, absoluteLogHeight_zero]
        have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ U.card := one_le_pow₀ (by norm_num)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      | succ k =>
        rw [mul_comm, Polynomial.coeff_mul_X]
        exact ihU k
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hsub_h := absoluteLogHeight_sub_le ((X * P_U).coeff i) (g a * P_U.coeff i)
    have hmul_h := absoluteLogHeight_mul_le (g a) (P_U.coeff i)
    have hga_h : absoluteLogHeight (g a) ≤ B := hg a (Finset.mem_cons_self a U)
    have hPU_i := ihU i
    have hpow_succ : (3 : ℝ) ^ (U.card + 1) = 3 * (3 : ℝ) ^ U.card := pow_succ' 3 U.card
    have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ U.card := one_le_pow₀ (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith

/-- **Explicit Closed-Form Elementary Constant for Projective Root Invariants (`∑_{k=2}ⁿ h_K(𝒥_k)`)**:
Built directly from `explicitSubexpAbcConst` using only elementary real arithmetic and zero
non-constructive choice. -/
noncomputable def explicitDepressedInvConst (n d_max : ℕ) (C_extra ε : ℝ) : ℝ :=
  let m_n : ℕ := n * (n - 1) * (n - 2)
  let ε₁ : ℝ := ε / (2 * (m_n : ℝ))
  let C_abc : ℝ := explicitSubexpAbcConst (m_n * d_max) ε₁ ε₁
  let P_rat : ℝ :=
    2 * C_abc * (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
      Real.exp (ε₁ * (d_max : ℝ) * C_extra)
  let N_pairs : ℕ := n * (n - 1)
  let K_poly : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (Real.log 2 + 2 * Real.log (n : ℝ) + 1) + 1)
  let K_slope : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) * (N_pairs : ℝ))
  (n : ℝ) * (K_poly + K_slope * P_rat) + 1

lemma explicitDepressedInvConst_pos {n : ℕ} (hn3 : 3 ≤ n) (d_max : ℕ) (C_extra ε : ℝ) :
    0 < explicitDepressedInvConst n d_max C_extra ε := by
  let m_n : ℕ := n * (n - 1) * (n - 2)
  have hm_n_ge6 : 6 ≤ m_n := by
    dsimp only [m_n]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn3 (by omega)) (by omega)
  have hm_n_rpos : (0 : ℝ) < (m_n : ℝ) := by exact_mod_cast (show 0 < m_n by omega)
  let ε₁ : ℝ := ε / (2 * (m_n : ℝ))
  have hC_abc_pos : 0 < explicitSubexpAbcConst (m_n * d_max) ε₁ ε₁ :=
    explicitSubexpAbcConst_pos _ _ _
  have hP_rat_pos :
      0 < 2 * explicitSubexpAbcConst (m_n * d_max) ε₁ ε₁ *
        (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
        Real.exp (ε₁ * (d_max : ℝ) * C_extra) :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (pow_pos hm_n_rpos _) _))
      (Real.exp_pos _)
  have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpow3_sub : 0 ≤ (3 : ℝ) ^ n - 1 := sub_nonneg.mpr hpow3
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let N_pairs : ℕ := n * (n - 1)
  have hKp_nn :
      0 ≤ 2 * ((d_max * n.factorial : ℕ) : ℝ) *
        ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (Real.log 2 + 2 * Real.log (n : ℝ) + 1) + 1) :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpow3_sub) (by linarith))
        zero_le_one)
  have hKs_nn :
      0 ≤ 2 * ((d_max * n.factorial : ℕ) : ℝ) *
        ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) * (N_pairs : ℝ)) :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpow3_sub) (by positivity))
        (by positivity))
  have hterm_nn : 0 ≤ (n : ℝ) *
      ((2 * ((d_max * n.factorial : ℕ) : ℝ) *
        ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (Real.log 2 + 2 * Real.log (n : ℝ) + 1) + 1)) +
      (2 * ((d_max * n.factorial : ℕ) : ℝ) *
        ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) * (N_pairs : ℝ))) *
        (2 * explicitSubexpAbcConst (m_n * d_max) ε₁ ε₁ *
          (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
          Real.exp (ε₁ * (d_max : ℝ) * C_extra))) :=
    mul_nonneg (Nat.cast_nonneg n) (add_nonneg hKp_nn (mul_nonneg hKs_nn hP_rat_pos.le))
  dsimp only [explicitDepressedInvConst]
  linarith

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Explicit-Constant Polynomial Height Bound on Projective Root Invariants (`∑_{k=2}ⁿ h_K(𝒥_k)`)**:
Exhibits `explicitDepressedInvConst n d_max C_extra ε` directly in the bound with no existential
quantifier. -/
theorem explicit_depressed_projective_invariants_height_bound
    (n : ℕ) (hn3 : 3 ≤ n) (d_max : ℕ) {C_extra : ℝ} (hC_extra : 0 ≤ C_extra)
    {ε : ℝ} (hε : 0 < ε) :
    let m_n : ℕ := n * (n - 1) * (n - 2)
    ∀ {K : Type u} [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d_max →
      ∀ (f₁ : K[X]),
        f₁.Monic →
        f₁.Separable →
        f₁.natDegree = n →
        f₁.coeff (n - 1) = 0 →
        ∀ (S S_rad : Finset (FinitePlace K)),
          siegelLogConductor S_rad ≤ siegelLogConductor S + C_extra →
          (∀ v : FinitePlace K, v ∉ S → v (2 : K) = 1 →
            ∃ (a_v b_v : K), a_v ≠ 0 ∧
              (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
              v (affineScalePoly f₁ a_v b_v).discr = 1) →
          (∀ v : FinitePlace K, v ∉ S_rad →
            ∃ (a_v b_v : K), a_v ≠ 0 ∧
              (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
              v (affineScalePoly f₁ a_v b_v).discr = 1) →
          (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
            explicitDepressedInvConst n d_max C_extra ε *
              |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                (((m_n - 1 : ℕ) : ℝ) + ε) := by
  intro m_n
  have hm_n_ge6 : 6 ≤ m_n := by
    dsimp only [m_n]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn3 (by omega)) (by omega)
  have hm_n_rpos : (0 : ℝ) < (m_n : ℝ) := by exact_mod_cast (show 0 < m_n by omega)
  let ε₁ : ℝ := ε / (2 * (m_n : ℝ))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  let C_abc : ℝ := explicitSubexpAbcConst (m_n * d_max) ε₁ ε₁
  have hC_abc_pos : 0 < C_abc := explicitSubexpAbcConst_pos _ _ _
  let P_rat : ℝ :=
    2 * C_abc * (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
      Real.exp (ε₁ * (d_max : ℝ) * C_extra)
  have hP_rat_pos : 0 < P_rat := by
    dsimp only [P_rat]
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.exp_pos _)
  let N_pairs : ℕ := n * (n - 1)
  let K_poly : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (Real.log 2 + 2 * Real.log (n : ℝ) + 1) + 1)
  let K_slope : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) * (N_pairs : ℝ))
  let C_inv : ℝ := explicitDepressedInvConst n d_max C_extra ε
  have hC_inv_def : C_inv = (n : ℝ) * (K_poly + K_slope * P_rat) + 1 := rfl
  intro K _ _ hdeg_K f₁ hmon hsep hdeg_n hcoeff_sub S S_rad hcond_rad hlocal_unram hlocal_rad
  let G := f₁.SplittingField
  letI : CharZero G := charZero_of_ringHom (algebraMap K G)
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ G := Module.Finite.trans K G
  letI : NumberField G := {}
  let φ_KG := algebraMap K G
  have hsp : (f₁.map φ_KG).Splits := Polynomial.SplittingField.splits f₁
  have hdeg_GK : Module.finrank K G ≤ n.factorial :=
    finrank_le_factorial_of_isSplittingField n f₁ hmon.ne_zero hdeg_n
  have hdeg_G_rat : Module.finrank ℚ G ≤ d_max * n.factorial := by
    rw [← Module.finrank_mul_finrank ℚ K G]
    exact Nat.mul_le_mul hdeg_K hdeg_GK
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  let M_main : ℝ := D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε)
  have hM_main_ge1 : 1 ≤ M_main :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  let R : Finset G := (f₁.map φ_KG).roots.toFinset
  have hnodup : (f₁.map φ_KG).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_map : (f₁.map φ_KG).natDegree = n := by
    rw [f₁.natDegree_map_eq_of_injective φ_KG.injective, hdeg_n]
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_map]
  let B_ratio : ℝ := P_rat * M_main
  have hBratio_nn : 0 ≤ B_ratio := mul_nonneg hP_rat_pos.le (zero_le_one.trans hM_main_ge1)
  have h3ratio :
      ∀ {a b c : G}, a ∈ R → b ∈ R → c ∈ R → a ≠ b → a ≠ c → b ≠ c →
        absoluteLogHeight ((a - c) / (b - c)) ≤ B_ratio := by
    intro a b c ha hb hc hab hac hbc
    have habc' :
        ∀ (L : Type u) [Field L] [NumberField L],
          Module.finrank ℚ L ≤
            (f₁.natDegree * (f₁.natDegree - 1) * (f₁.natDegree - 2)) * d_max →
          ∀ x : L, ∀ hx0 : x ≠ 0, ∀ hx1 : x ≠ 1,
            (Module.finrank ℚ L : ℝ) * absoluteLogHeight x ≤
              C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
                Real.exp (ε₁ * logarithmicRadical x) := by
      rw [hdeg_n]
      exact fun L _ _ hL x hx0 hx1 =>
        explicit_linear_discriminant_uniform_abc_eps_subexponential.{u}
          (m_n * d_max) hε₁ hε₁ hL hx0 hx1
    have hraw := three_root_ratio_height_le_of_local_models
      hC_abc_pos hε₁ hdeg_K hmon hsep (by rw [hdeg_n]; exact hn3) hsp habc'
      S S_rad hlocal_unram hlocal_rad ha hb hc hab hac hbc
    dsimp only at hraw
    rw [hdeg_n] at hraw
    have hnK_cond :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad ≤
          Real.log N_S + (d_max : ℝ) * C_extra := by
      have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
      have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
      have hS_eq :
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S = Real.log N_S := by
        unfold siegelLogConductor
        rw [mul_div_cancel₀ _ hnK_pos.ne']
        dsimp only [N_S]
        exact (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
      calc
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad
          ≤ (Module.finrank ℚ K : ℝ) * (siegelLogConductor S + C_extra) :=
            mul_le_mul_of_nonneg_left hcond_rad hnK_pos.le
        _ = (Module.finrank ℚ K : ℝ) * siegelLogConductor S +
              (Module.finrank ℚ K : ℝ) * C_extra := by ring
        _ ≤ Real.log N_S + (d_max : ℝ) * C_extra := by
            rw [hS_eq]
            exact add_le_add_right (mul_le_mul_of_nonneg_right hnK_le hC_extra) (Real.log N_S)
    have hexp_le :
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad) ≤
          Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁ := by
      have h1 :
          ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad ≤
            ε₁ * (d_max : ℝ) * C_extra + ε₁ * Real.log N_S := by
        nlinarith [hnK_cond, hε₁]
      calc
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad)
          ≤ Real.exp (ε₁ * (d_max : ℝ) * C_extra + ε₁ * Real.log N_S) :=
            Real.exp_le_exp.mpr h1
        _ = Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁ := by
            rw [Real.exp_add, Real.rpow_def_of_pos hNS_pos, mul_comm (Real.log N_S)]
    have hexp_DK : (m_n : ℝ) * (1 + ε₁) ≤ (m_n : ℝ) + ε := by
      dsimp only [ε₁]
      have : (m_n : ℝ) * (1 + ε / (2 * (m_n : ℝ))) = (m_n : ℝ) + ε / 2 := by
        field_simp [hm_n_rpos.ne']
      linarith
    have hexp_NS : (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) + ε₁ ≤ ((m_n - 1 : ℕ) : ℝ) + ε := by
      have hsub_eq : ((m_n - 1 : ℕ) : ℝ) + 1 = (m_n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m_n by omega)
      dsimp only [ε₁]
      have hlin :
          (((m_n - 1 : ℕ) : ℝ) * (1 + ε / (2 * (m_n : ℝ)))) + ε / (2 * (m_n : ℝ)) =
            ((m_n - 1 : ℕ) : ℝ) + (((m_n - 1 : ℕ) : ℝ) + 1) * (ε / (2 * (m_n : ℝ))) := by ring
      rw [hlin, hsub_eq]
      have hr2 : (m_n : ℝ) * (ε / (2 * (m_n : ℝ))) = ε / 2 := by
        field_simp [hm_n_rpos.ne']
      linarith
    calc
      absoluteLogHeight ((a - c) / (b - c))
        ≤ 2 * C_abc * (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
            D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            N_S ^ (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) *
            (Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁) :=
          hraw.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = P_rat * (D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            (N_S ^ (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) * N_S ^ ε₁)) := by
          dsimp only [P_rat]; ring
      _ = P_rat * (D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            N_S ^ ((((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) + ε₁)) := by
          rw [← Real.rpow_add hNS_pos]
      _ ≤ P_rat * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hDK_ge1 hexp_DK)
              (Real.rpow_le_rpow_of_exponent_le hNS_ge1 hexp_NS)
              (Real.rpow_nonneg hNS_pos.le _)
              (Real.rpow_nonneg hDK_pos.le _))
            hP_rat_pos.le
  have h3ratio_left :
      ∀ {a b c : G}, a ∈ R → b ∈ R → c ∈ R → a ≠ b → a ≠ c → b ≠ c →
        absoluteLogHeight ((a - c) / (a - b)) ≤ B_ratio := by
    intro a b c ha hb hc hab hac hbc
    have heq : (a - c) / (a - b) = (c - a) / (b - a) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hab.symm)]
      ring
    rw [heq]
    exact h3ratio hc hb ha hbc.symm hac.symm hab.symm
  have hcard3 : 3 ≤ R.card := by omega
  obtain ⟨T₃, hT₃_sub, hT₃_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard3
  obtain ⟨α₁, α₂, α₃, h12, _, _, hT₃_eq⟩ := Finset.card_eq_three.mp hT₃_card
  have hα₁_R : α₁ ∈ R := hT₃_sub (by rw [hT₃_eq]; simp)
  have hα₂_R : α₂ ∈ R := hT₃_sub (by rw [hT₃_eq]; simp)
  let δ₁₂ : G := α₁ - α₂
  have hδ₁₂_ne : δ₁₂ ≠ 0 := sub_ne_zero.mpr h12
  have hpair_ratio :
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        absoluteLogHeight ((x - y) / δ₁₂) ≤ 2 * B_ratio := by
    intro x hx y hy hxy
    dsimp only [δ₁₂]
    by_cases hx1 : x = α₁
    · by_cases hy2 : y = α₂
      · rw [hx1, hy2, div_self hδ₁₂_ne, absoluteLogHeight_one]; linarith
      · rw [hx1]
        have hxy' : α₁ ≠ y := hx1 ▸ hxy
        have := h3ratio_left hα₁_R hα₂_R hy h12 hxy' (Ne.symm hy2)
        linarith
    · by_cases hx2 : x = α₂
      · by_cases hy1 : y = α₁
        · rw [hx2, hy1]
          have hneg : (α₂ - α₁) / (α₁ - α₂) = -1 := by rw [div_eq_iff hδ₁₂_ne]; ring
          rw [hneg, absoluteLogHeight_neg, absoluteLogHeight_one]; linarith
        · rw [hx2]
          have hxy' : α₂ ≠ y := hx2 ▸ hxy
          have hneg : (α₂ - y) / (α₁ - α₂) = -((α₂ - y) / (α₂ - α₁)) := by
            rw [div_eq_iff hδ₁₂_ne]
            have hba : -((α₂ - y) / (α₂ - α₁)) * (α₁ - α₂) =
                ((α₂ - y) / (α₂ - α₁)) * (α₂ - α₁) := by ring
            rw [hba, div_mul_cancel₀ _ (sub_ne_zero.mpr h12.symm)]
          rw [hneg, absoluteLogHeight_neg]
          have := h3ratio_left hα₂_R hα₁_R hy h12.symm hxy' (Ne.symm hy1)
          linarith
      · by_cases hy1 : y = α₁
        · rw [hy1]
          have hneg : (x - α₁) / (α₁ - α₂) = -((α₁ - x) / (α₁ - α₂)) := by
            rw [div_eq_iff hδ₁₂_ne, neg_mul, div_mul_cancel₀ _ hδ₁₂_ne]; ring
          rw [hneg, absoluteLogHeight_neg]
          have := h3ratio_left hα₁_R hα₂_R hx h12 (Ne.symm hx1) (Ne.symm hx2)
          linarith
        · have hx1_ne : x - α₁ ≠ 0 := sub_ne_zero.mpr hx1
          have hsplit :
              (x - y) / (α₁ - α₂) = ((x - y) / (x - α₁)) * (-((α₁ - x) / (α₁ - α₂))) := by
            rw [mul_neg, div_mul_div_comm, ← neg_div,
              div_eq_div_iff hδ₁₂_ne (mul_ne_zero hx1_ne hδ₁₂_ne)]
            ring
          rw [hsplit]
          have hm_le := absoluteLogHeight_mul_le ((x - y) / (x - α₁)) (-((α₁ - x) / (α₁ - α₂)))
          rw [absoluteLogHeight_neg] at hm_le
          have hr1 := h3ratio_left hx hα₁_R hy hx1 hxy (Ne.symm hy1)
          have hr2 := h3ratio_left hα₁_R hα₂_R hx h12 (Ne.symm hx1) (Ne.symm hx2)
          linarith
  have hf₁G_prod : f₁.map φ_KG = ∏ β ∈ R, (X - C β) := by
    have h1 := hsp.eq_prod_roots_of_monic (hmon.map φ_KG)
    rw [petsche_multiset_map_prod_of_nodup hnodup] at h1
    exact h1
  have hsum_roots_zero : ∑ β ∈ R, β = 0 := by
    obtain ⟨_, _, hsub_coeff⟩ := petsche_prod_X_sub_C_monic_deg_subleading R (fun β : G => β)
    have h1 := hsub_coeff (by omega)
    rw [hcard_R, ← hf₁G_prod, Polynomial.coeff_map, hcoeff_sub, map_zero] at h1
    exact neg_eq_zero.mp h1.symm
  let B_root : ℝ := 2 * Real.log (n : ℝ) + 2 * (n : ℝ) * B_ratio
  have hBroot_nn : 0 ≤ B_root := by
    dsimp only [B_root]
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith
  have hnorm_root_le : ∀ β ∈ R, absoluteLogHeight (δ₁₂⁻¹ * β) ≤ B_root := by
    intro β hβ
    have hn_ne : (n : G) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_eq : δ₁₂⁻¹ * β = (∑ γ ∈ R, ((β - γ) / δ₁₂)) / (n : G) := by
      have hsum_eq : (∑ γ ∈ R, ((β - γ) / δ₁₂)) = (n : G) * (δ₁₂⁻¹ * β) := by
        have hpt : ∀ γ ∈ R, (β - γ) / δ₁₂ = δ₁₂⁻¹ * β - δ₁₂⁻¹ * γ := fun _ _ => by
          rw [div_eq_mul_inv]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, hcard_R,
          nsmul_eq_mul, ← Finset.mul_sum, hsum_roots_zero, mul_zero, sub_zero]
      rw [hsum_eq, mul_div_cancel_left₀ _ hn_ne]
    rw [hβ_eq]
    have hd := absoluteLogHeight_div_le (∑ γ ∈ R, ((β - γ) / δ₁₂)) (n : G)
    have hs := absoluteLogHeight_finset_sum_le R (fun γ => (β - γ) / δ₁₂)
    rw [hcard_R] at hs
    have hterm_le : ∀ γ ∈ R, absoluteLogHeight ((β - γ) / δ₁₂) ≤ 2 * B_ratio := by
      intro γ hγ
      by_cases hβγ : β = γ
      · subst hβγ; rw [sub_self, zero_div, absoluteLogHeight_zero]; linarith
      · exact hpair_ratio β hβ γ hγ hβγ
    have hsum_le : (∑ γ ∈ R, absoluteLogHeight ((β - γ) / δ₁₂)) ≤ (n : ℝ) * (2 * B_ratio) := by
      have h1 := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at h1
      exact h1
    have hn_h := absoluteLogHeight_natCast_le (K := G) n
    dsimp only [B_root]
    linarith
  let f_norm : G[X] := affineScalePoly (f₁.map φ_KG) δ₁₂ 0
  have hfnorm_prod : f_norm = ∏ β ∈ R, (X - C (δ₁₂⁻¹ * β)) := by
    have h1 := affineScalePoly_map_eq_prod_roots (F := G) (L := G) (hmon.map φ_KG) hsep.map
      (by simpa using hsp) hδ₁₂_ne 0
    simpa [f_norm, R] using h1
  have hfnorm_coeff_h :
      ∀ i : ℕ,
        absoluteLogHeight (f_norm.coeff i) ≤
          ((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root) := by
    intro i
    rw [hfnorm_prod, ← hcard_R]
    exact petsche_coeff_prod_X_sub_C_height_le R (fun β => δ₁₂⁻¹ * β) hBroot_nn hnorm_root_le i
  have hcomp_poly_G : ∀ (P : G[X]) (j : ℕ),
      (P.comp (C δ₁₂ * X)).coeff j = P.coeff j * δ₁₂ ^ j := by
    intro P j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  have hfnorm_coeff_eq :
      ∀ k : ℕ, k ≤ n →
        f_norm.coeff (n - k) = (δ₁₂⁻¹) ^ k * φ_KG (f₁.coeff (n - k)) := by
    intro k hk
    dsimp only [f_norm, affineScalePoly]
    rw [hdeg_map, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
      hcomp_poly_G (f₁.map φ_KG) (n - k), Polynomial.coeff_map]
    have hsplit : (δ₁₂⁻¹) ^ n = (δ₁₂⁻¹) ^ k * (δ₁₂⁻¹) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hsplit, mul_comm (φ_KG _), mul_assoc ((δ₁₂⁻¹) ^ k), ← mul_assoc ((δ₁₂⁻¹) ^ (n - k)),
      ← mul_pow, inv_mul_cancel₀ hδ₁₂_ne, one_pow, one_mul]
  let prodRat : G := ∏ x ∈ R, ∏ y ∈ R.erase x, (δ₁₂ / (x - y))
  have hdiscr_mul_prodRat :
      ((-1 : G) ^ (n * (n - 1) / 2) * φ_KG f₁.discr) * prodRat = δ₁₂ ^ N_pairs := by
    have hprod_d := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg_n]; omega) hsp
    dsimp only at hprod_d
    rw [hdeg_n] at hprod_d
    rw [← hprod_d]
    dsimp only [prodRat]
    rw [← Finset.prod_mul_distrib]
    have hinner :
        ∀ x ∈ R,
          (∏ y ∈ R.erase x, (x - y)) * (∏ y ∈ R.erase x, (δ₁₂ / (x - y))) =
            δ₁₂ ^ (n - 1) := by
      intro x hx
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ y ∈ R.erase x, (x - y) * (δ₁₂ / (x - y)) = δ₁₂ := fun y hy =>
        mul_div_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem hx, hcard_R]
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, hcard_R, ← pow_mul, Nat.mul_comm (n - 1) n]
  have hprodRat_height :
      absoluteLogHeight prodRat ≤ (N_pairs : ℝ) * (2 * B_ratio) := by
    dsimp only [prodRat]
    have houter := absoluteLogHeight_finset_prod_le R
      (fun x => ∏ y ∈ R.erase x, (δ₁₂ / (x - y)))
    have hper_x :
        ∀ x ∈ R,
          absoluteLogHeight (∏ y ∈ R.erase x, (δ₁₂ / (x - y))) ≤
            ((n - 1 : ℕ) : ℝ) * (2 * B_ratio) := by
      intro x hx
      have hi := (absoluteLogHeight_finset_prod_le (R.erase x) (fun y => δ₁₂ / (x - y))).trans
        (Finset.sum_le_sum (g := fun _ => 2 * B_ratio) fun y hy => by
          have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          rw [← absoluteLogHeight_inv (δ₁₂ / (x - y)), inv_div]
          exact hpair_ratio x hx y (Finset.mem_of_mem_erase hy) hxy)
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, hcard_R, nsmul_eq_mul] at hi
      exact hi
    have hsum := houter.trans (Finset.sum_le_sum hper_x)
    rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at hsum
    have hrw : (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 * B_ratio)) = (N_pairs : ℝ) * (2 * B_ratio) := by
      dsimp only [N_pairs]; push_cast; ring
    rwa [hrw] at hsum
  have hJk_le :
      ∀ k ∈ Finset.Icc 2 n,
        absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
          (K_poly + K_slope * P_rat) * M_main := by
    intro k hk
    have hk_le_n : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hdiscr_ne : f₁.discr ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero, zero_mul] at hdiscr_mul_prodRat
      exact pow_ne_zero N_pairs hδ₁₂_ne hdiscr_mul_prodRat.symm
    have hJk_G :
        φ_KG (projectiveRootInvariant f₁ k) =
          (((-1 : G) ^ (n * (n - 1) / 2)) ^ k) *
            ((f_norm.coeff (n - k)) ^ N_pairs * prodRat ^ k) := by
      unfold projectiveRootInvariant
      rw [hdeg_n, map_div₀, map_pow, map_pow, hfnorm_coeff_eq k hk_le_n, mul_pow]
      have hdiscrG_ne : φ_KG f₁.discr ≠ 0 := (map_ne_zero φ_KG).mpr hdiscr_ne
      have hprodRat_eq :
          ((-1 : G) ^ (n * (n - 1) / 2)) ^ k * prodRat ^ k =
            (δ₁₂ ^ N_pairs) ^ k / (φ_KG f₁.discr) ^ k := by
        rw [eq_div_iff (pow_ne_zero k hdiscrG_ne)]
        have h1 :
            (((-1 : G) ^ (n * (n - 1) / 2)) ^ k * prodRat ^ k) * (φ_KG f₁.discr) ^ k =
              (((-1 : G) ^ (n * (n - 1) / 2) * φ_KG f₁.discr) * prodRat) ^ k := by ring
        rw [h1, hdiscr_mul_prodRat]
      have hcancel_δ :
          ((δ₁₂⁻¹) ^ k) ^ N_pairs * (δ₁₂ ^ N_pairs) ^ k = 1 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm N_pairs k, ← mul_pow,
          inv_mul_cancel₀ hδ₁₂_ne, one_pow]
      calc
        φ_KG (f₁.coeff (n - k)) ^ N_pairs / φ_KG f₁.discr ^ k
          = φ_KG (f₁.coeff (n - k)) ^ N_pairs * (((δ₁₂⁻¹) ^ k) ^ N_pairs * (δ₁₂ ^ N_pairs) ^ k) /
              φ_KG f₁.discr ^ k := by rw [hcancel_δ, mul_one]
        _ = ((δ₁₂⁻¹) ^ k) ^ N_pairs * φ_KG (f₁.coeff (n - k)) ^ N_pairs *
              ((δ₁₂ ^ N_pairs) ^ k / φ_KG f₁.discr ^ k) := by ring
        _ = ((-1 : G) ^ (n * (n - 1) / 2)) ^ k *
              ((((δ₁₂⁻¹) ^ k) ^ N_pairs * φ_KG (f₁.coeff (n - k)) ^ N_pairs) * prodRat ^ k) := by
              rw [← hprodRat_eq]; ring
    have hJk_hG :
        absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) ≤
          (N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
            (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)) := by
      rw [hJk_G]
      have h1 := absoluteLogHeight_mul_le
        (((-1 : G) ^ (n * (n - 1) / 2)) ^ k)
        ((f_norm.coeff (n - k)) ^ N_pairs * prodRat ^ k)
      rw [absoluteLogHeight_pow, absoluteLogHeight_pow, absoluteLogHeight_neg,
        absoluteLogHeight_one, mul_zero, mul_zero, zero_add] at h1
      have h2 := absoluteLogHeight_mul_le ((f_norm.coeff (n - k)) ^ N_pairs) (prodRat ^ k)
      rw [absoluteLogHeight_pow, absoluteLogHeight_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left (hfnorm_coeff_h (n - k)) (Nat.cast_nonneg N_pairs)
      have hk_cast_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
      have hprodRat_nn : 0 ≤ (N_pairs : ℝ) * (2 * B_ratio) := by positivity
      have h4 : (k : ℝ) * absoluteLogHeight prodRat ≤ (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)) :=
        (mul_le_mul_of_nonneg_left hprodRat_height (Nat.cast_nonneg k)).trans
          (mul_le_mul_of_nonneg_right hk_cast_le hprodRat_nn)
      linarith
    have hdesc := absoluteLogHeight_le_baseChange (L := G) (projectiveRootInvariant f₁ k)
    have hnG_le : (Module.finrank ℚ G : ℝ) ≤ ((d_max * n.factorial : ℕ) : ℝ) := by
      exact_mod_cast hdeg_G_rat
    have hstep1 :
        absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
          2 * ((d_max * n.factorial : ℕ) : ℝ) *
            ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
              (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio))) := by
      have ha :
          2 * (Module.finrank ℚ G : ℝ) *
              absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) ≤
            2 * ((d_max * n.factorial : ℕ) : ℝ) *
              absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnG_le zero_le_two)
          (absoluteLogHeight_nonneg _)
      exact (hdesc.trans ha).trans (mul_le_mul_of_nonneg_left hJk_hG (by positivity))
    have hregroup :
        2 * ((d_max * n.factorial : ℕ) : ℝ) *
            ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
              (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio))) ≤
          K_poly + K_slope * B_ratio := by
      have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hdiff_eq :
          (K_poly + K_slope * B_ratio) -
            (2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
                (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)))) =
            2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) + 1) := by
        dsimp only [K_poly, K_slope, B_root]; ring
      have hdiff_nn :
          0 ≤ 2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) + 1) :=
        mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) zero_le_one)
      linarith
    have hM_absorb : K_poly ≤ K_poly * M_main := by
      have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hlogn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hKp_nn : 0 ≤ K_poly := by
        dsimp only [K_poly]
        exact mul_nonneg (by positivity)
          (add_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by linarith))
            zero_le_one)
      exact le_mul_of_one_le_right hKp_nn hM_main_ge1
    dsimp only [B_ratio] at hregroup
    linarith [hstep1, hregroup, hM_absorb]
  have hsum_Jk := Finset.sum_le_sum hJk_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_Jk
  have hcard_le : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show n + 1 - 2 ≤ n by omega)
  have hval_nn : 0 ≤ (K_poly + K_slope * P_rat) * M_main := by
    have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hKp_nn : 0 ≤ K_poly := by
      dsimp only [K_poly]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by linarith))
          zero_le_one)
    have hKs_nn : 0 ≤ K_slope := by
      dsimp only [K_slope]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by positivity))
          (by positivity))
    exact mul_nonneg (add_nonneg hKp_nn (mul_nonneg hKs_nn hP_rat_pos.le))
      (zero_le_one.trans hM_main_ge1)
  have htot :
      (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        (n : ℝ) * ((K_poly + K_slope * P_rat) * M_main) :=
    hsum_Jk.trans (mul_le_mul_of_nonneg_right hcard_le hval_nn)
  have hC_eq :
      C_inv * M_main =
        C_inv * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_eq, hC_inv_def]
  nlinarith [htot, hM_main_ge1]

/-- **Explicit Closed-Form Elementary Constant for Petsche's Cubic Shafarevich and Minimal
Critical Discriminant Theorem (`d = 3`, `m_4 = 24`)**:
Built directly from `explicitDepressedInvConst 4 d_max (Real.log 2) ε` using only elementary real
arithmetic and zero non-constructive choice, with zero dependence on $h_K$, $h_S$, $R_K$, or $|S|$. -/
noncomputable def explicitPetscheCubicConst (d_max : ℕ) (ε : ℝ) : ℝ :=
  let C_inv : ℝ := explicitDepressedInvConst 4 d_max (Real.log 2) ε
  let C_fu : ℝ := 4 * (Real.log 3 + 1 + 1 + Real.log 2 + (1 / 6 : ℝ) * C_inv)
  let C_coeff : ℝ := Real.log 108 + Real.log 36 + Real.log 24 + Real.log 4 + 3 * C_fu + 1
  35280 * (Real.log 48 + 3 * C_coeff) + Real.log 5040 + C_coeff

lemma explicitPetscheCubicConst_pos (d_max : ℕ) (ε : ℝ) :
    0 < explicitPetscheCubicConst d_max ε := by
  have hC_inv_pos : 0 < explicitDepressedInvConst 4 d_max (Real.log 2) ε :=
    explicitDepressedInvConst_pos (by omega) d_max (Real.log 2) ε
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hl24 : 0 ≤ Real.log (24 : ℝ) := Real.log_nonneg (by norm_num)
  have hl36 : 0 ≤ Real.log (36 : ℝ) := Real.log_nonneg (by norm_num)
  have hl48 : 0 ≤ Real.log (48 : ℝ) := Real.log_nonneg (by norm_num)
  have hl108 : 0 ≤ Real.log (108 : ℝ) := Real.log_nonneg (by norm_num)
  have hl5040 : 0 ≤ Real.log (5040 : ℝ) := Real.log_nonneg (by norm_num)
  dsimp only [explicitPetscheCubicConst]
  positivity

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Core explicit-constant class-number-free and regulator-free Petsche cubic Shafarevich theorem
requiring local critically separable good reduction only at non-polar places outside $S$ with
$v(\lambda) = 1$. -/
theorem petsche_cubic_effective_shafarevich_core
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ {K : Type u} [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d_max →
      ∀ (S : Finset (FinitePlace K)) {lam : K} (φ : PetscheCubicMap K lam),
        (∀ v : FinitePlace K, v ∉ S → v lam = 1 →
          φ.HasCriticallySeparableGoodReductionAt v) →
        ∃ φ_std : PetscheCubicMap K lam,
          PetscheCubicMap.AutInfIsom φ φ_std ∧
          φ_std.a₂ = 0 ∧
          φ_std.b₁ = 0 ∧
          (∀ v : FinitePlace K,
            v φ_std.a₁ ≤ 1 ∧ v φ_std.a₀ ≤ 1 ∧ v (lam⁻¹ * φ_std.b₀) ≤ 1) ∧
          (∀ v : FinitePlace K, v lam ≤ 1 → φ_std.IsIntegralAtPlace v) ∧
          max (max (absoluteLogHeight φ_std.a₁) (absoluteLogHeight φ_std.a₀))
            (max (absoluteLogHeight φ_std.b₀) (absoluteLogHeight (lam⁻¹ * φ_std.b₀))) ≤
            explicitPetscheCubicConst d_max ε *
              |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
              Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) ∧
          φ.petscheLogMinCritDiscr ≤
            explicitPetscheCubicConst d_max ε *
              |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
              Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) := by
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hl24 : 0 ≤ Real.log (24 : ℝ) := Real.log_nonneg (by norm_num)
  have hl36 : 0 ≤ Real.log (36 : ℝ) := Real.log_nonneg (by norm_num)
  have hl48 : 0 ≤ Real.log (48 : ℝ) := Real.log_nonneg (by norm_num)
  have hl108 : 0 ≤ Real.log (108 : ℝ) := Real.log_nonneg (by norm_num)
  have hl5040 : 0 ≤ Real.log (5040 : ℝ) := Real.log_nonneg (by norm_num)
  let C_inv : ℝ := explicitDepressedInvConst 4 d_max (Real.log 2) ε
  have hC_inv_pos : 0 < C_inv := explicitDepressedInvConst_pos (by omega) d_max (Real.log 2) ε
  let C_fu : ℝ := 4 * (Real.log 3 + 1 + 1 + Real.log 2 + (1 / 6 : ℝ) * C_inv)
  have hC_fu_pos : 0 < C_fu := by dsimp only [C_fu]; positivity
  let C_coeff : ℝ := Real.log 108 + Real.log 36 + Real.log 24 + Real.log 4 + 3 * C_fu + 1
  have hC_coeff_pos : 0 < C_coeff := by dsimp only [C_coeff]; positivity
  let C_pet : ℝ := explicitPetscheCubicConst d_max ε
  have hC_pet_def : C_pet = 35280 * (Real.log 48 + 3 * C_coeff) + Real.log 5040 + C_coeff := rfl
  intro K _ _ hdeg_K S lam φ hgood_np
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
  have hdmax_ge1 : (1 : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hd_pos.trans_le hdeg_K
  have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
  let f₁ : K[X] := φ.centered.monicWronskian
  have hf₁_mon : f₁.Monic := φ.centered.monicWronskian_monic
  have hf₁_sep : f₁.Separable := φ.centered.monicWronskian_separable
  have hf₁_deg : f₁.natDegree = 4 := φ.centered.monicWronskian_natDegree
  have hf₁_sub : f₁.coeff 3 = 0 := φ.centered_monicWronskian_coeff_three
  let S_eff : Finset (FinitePlace K) := S ∪ sUnitSupport lam φ.hlam
  have hlocal_eff :
      ∀ v : FinitePlace K, v ∉ S_eff →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f₁ a_v b_v).discr = 1 := by
    intro v hv_not
    have hv_notS : v ∉ S := fun h => hv_not (Finset.mem_union_left _ h)
    have hv_not_lam : v ∉ sUnitSupport lam φ.hlam :=
      fun h => hv_not (Finset.mem_union_right _ h)
    have hv_lam : v lam = 1 :=
      by_contra fun hne => hv_not_lam ((mem_sUnitSupport_iff φ.hlam v).mpr hne)
    obtain ⟨σ_v, hσ_int, hσ_discr⟩ := hgood_np v hv_notS hv_lam
    let τ_v : AutInf K := σ_v * (φ.centerTrans)⁻¹
    have hτ_eq : τ_v • φ.centered = σ_v • φ := by
      dsimp only [τ_v, PetscheCubicMap.centered]
      rw [mul_smul, inv_smul_smul]
    let a_v : K := ((τ_v.α⁻¹ : Kˣ) : K)
    have ha_v : a_v ≠ 0 := (τ_v.α⁻¹).ne_zero
    let b_v : K := -a_v * τ_v.β
    have hpoly_eq : affineScalePoly f₁ a_v b_v = (σ_v • φ).monicWronskian := by
      dsimp only [f₁, a_v, b_v]
      rw [← PetscheCubicMap.smul_monicWronskian τ_v φ.centered, hτ_eq]
    refine ⟨a_v, b_v, ha_v, fun i => ?_, ?_⟩
    · rw [hpoly_eq]
      dsimp only [PetscheCubicMap.monicWronskian]
      rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hv_lam, inv_one, one_mul]
      exact PetscheCubicMap.finitePlace_wronskianPoly_coeff_le_one hσ_int i
    · rw [hpoly_eq]
      have hcd := (σ_v • φ).critDiscr_eq_lam_pow_six_mul
      have h1 := congrArg v hcd
      rw [hσ_discr, map_mul, map_pow, hv_lam, one_pow, one_mul] at h1
      exact h1.symm
  obtain ⟨u, hu_ne, hfu_fin, hfu_ht⟩ :=
    exists_scaled_depressed_quartic_height_le hf₁_mon hf₁_sep hf₁_deg hf₁_sub S_eff hlocal_eff
  let f_u : K[X] := affineScalePoly f₁ (u⁻¹) 0
  -- Apply `depressed_projective_invariants_height_bound` for `n = 4` (`m_4 = 24`)
  let S_rad : Finset (FinitePlace K) := S_eff ∪ sUnitSupport (2 : K) two_ne_zero
  have hcond_rad : siegelLogConductor S_rad ≤ siegelLogConductor S_eff + Real.log 2 := by
    have h1 := TruthMines.HyperellipticEffectiveShafarevich.siegelLogConductor_union_le
      S_eff (sUnitSupport (2 : K) two_ne_zero)
    have h2 := siegelLogConductor_sUnitSupport_natCast_le (K := K) (m := 2) (by norm_num)
    norm_num at h2
    dsimp only [S_rad]; linarith
  have hinv_le :=
    explicit_depressed_projective_invariants_height_bound.{u} 4 (by omega) d_max hl2 hε
      hdeg_K f₁ hf₁_mon hf₁_sep hf₁_deg (by simpa using hf₁_sub)
      S_eff S_rad hcond_rad
      (fun v hv _ => hlocal_eff v hv)
      (fun v hv => hlocal_eff v fun h => hv (Finset.mem_union_left _ h))
  -- Construct `ψ_u` and `φ_std := σ_6 • ψ_u`
  let σ_u : AutInf K := ⟨Units.mk0 u hu_ne, 0⟩
  let ψ_u : PetscheCubicMap K lam := σ_u • φ.centered
  have hψu_a2 : ψ_u.a₂ = 0 := by
    change u * φ.centered.a₂ - (3 - lam) * 0 = 0
    rw [φ.centered_a₂]; ring
  have hψu_b1 : ψ_u.b₁ = 0 := by
    change u * φ.centered.b₁ - 2 * lam * 0 = 0
    rw [φ.centered_b₁]; ring
  have hψu_W : ψ_u.monicWronskian = f_u := by
    dsimp only [ψ_u, f_u]
    rw [PetscheCubicMap.smul_monicWronskian]
    have h1 : ((σ_u.α⁻¹ : Kˣ) : K) = u⁻¹ := Units.val_inv_eq_inv_val σ_u.α
    have h2 : -(u⁻¹) * σ_u.β = 0 := by
      change -(u⁻¹) * 0 = 0; ring
    rw [h1, h2]
  obtain ⟨hsyz_a0, hsyz_q, hsyz_b0⟩ :=
    PetscheCubicMap.catalan_quadratic_syzygies hψu_a2 hψu_b1
  rw [hψu_W] at hsyz_a0 hsyz_q hsyz_b0
  obtain ⟨hψu_a1_int, hψu_a1_ht⟩ :=
    quadratic_root_integrality_and_height_le hsyz_q (hfu_fin 2) (hfu_fin 0)
  let σ_6 : AutInf K := ⟨Units.mk0 (6 : K) (by norm_num), 0⟩
  let φ_std : PetscheCubicMap K lam := σ_6 • ψ_u
  have hiso : PetscheCubicMap.AutInfIsom φ φ_std :=
    ⟨(σ_6 * σ_u) * φ.centerTrans, by
      dsimp only [φ_std, ψ_u, PetscheCubicMap.centered]
      rw [mul_smul, mul_smul]⟩
  have hstd_a2 : φ_std.a₂ = 0 := by
    change (6 : K) * ψ_u.a₂ - (3 - lam) * 0 = 0
    rw [hψu_a2]; ring
  have hstd_b1 : φ_std.b₁ = 0 := by
    change (6 : K) * ψ_u.b₁ - 2 * lam * 0 = 0
    rw [hψu_b1]; ring
  have hstd_a1 : φ_std.a₁ = (36 : K) * ψ_u.a₁ := by
    change (6 : K) ^ 2 * ψ_u.a₁ + ((6 : K) * ψ_u.b₁ - 2 * (6 : K) * ψ_u.a₂) * 0 +
      (3 - 2 * lam) * 0 ^ 2 = (36 : K) * ψ_u.a₁
    ring
  have hstd_a0 : φ_std.a₀ = -((108 : K) * f_u.coeff 1) := by
    have hc : φ_std.a₀ = (108 : K) * (2 * ψ_u.a₀) := by
      change (6 : K) ^ 3 * ψ_u.a₀ + ((6 : K) ^ 2 * ψ_u.b₀ - (6 : K) ^ 2 * ψ_u.a₁) * 0 +
        ((6 : K) * ψ_u.a₂ - (6 : K) * ψ_u.b₁) * 0 ^ 2 + (lam - 1) * 0 ^ 3 =
        (108 : K) * (2 * ψ_u.a₀)
      ring
    rw [hc, hsyz_a0]; ring
  have hstd_b0 : φ_std.b₀ = lam * ((12 : K) * (ψ_u.a₁ + f_u.coeff 2)) := by
    have hc : φ_std.b₀ = (12 : K) * (3 * ψ_u.b₀) := by
      change lam * 0 ^ 2 - (6 : K) * ψ_u.b₁ * 0 + (6 : K) ^ 2 * ψ_u.b₀ =
        (12 : K) * (3 * ψ_u.b₀)
      ring
    rw [hc, hsyz_b0]; ring
  have hstd_b0_div : lam⁻¹ * φ_std.b₀ = (12 : K) * (ψ_u.a₁ + f_u.coeff 2) := by
    rw [hstd_b0, inv_mul_cancel_left₀ φ.hlam]
  have hv_nat : ∀ (v : FinitePlace K) (m : ℕ), v (m : K) ≤ 1 := fun v m => by
    have hcoe : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by norm_cast
    rw [hcoe, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)
  have hstd_glob_part :
      ∀ v : FinitePlace K,
        v φ_std.a₁ ≤ 1 ∧ v φ_std.a₀ ≤ 1 ∧ v (lam⁻¹ * φ_std.b₀) ≤ 1 := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · rw [hstd_a1]
      exact PetscheCubicMap.finitePlace_mul_le_one v (hv_nat v 36) (hψu_a1_int v)
    · rw [hstd_a0, map_neg_eq_map]
      exact PetscheCubicMap.finitePlace_mul_le_one v (hv_nat v 108) (hfu_fin 1 v)
    · rw [hstd_b0_div]
      exact PetscheCubicMap.finitePlace_mul_le_one v (hv_nat v 12)
        ((FinitePlace.add_le v _ _).trans (max_le (hψu_a1_int v) (hfu_fin 2 v)))
  have hstd_nonpolar : ∀ v : FinitePlace K, v lam ≤ 1 → φ_std.IsIntegralAtPlace v := by
    intro v hv_lam
    obtain ⟨h1, h2, h3⟩ := hstd_glob_part v
    refine ⟨hv_lam, ?_, h1, h2, ?_, ?_⟩
    · rw [hstd_a2, map_zero]; exact zero_le_one
    · rw [hstd_b1, map_zero]; exact zero_le_one
    · have hb : φ_std.b₀ = lam * (lam⁻¹ * φ_std.b₀) := by
        rw [mul_inv_cancel_left₀ φ.hlam]
      rw [hb]
      exact PetscheCubicMap.finitePlace_mul_le_one v hv_lam h3
  -- Quantitative height bounds in terms of `M_pet`
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  have hv_nat_ge1 : ∀ v : FinitePlace K, 1 ≤ Ideal.absNorm v.maximalIdeal.asIdeal :=
    fun v => (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast hv_nat_ge1 v
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ => hv_nat_ge1 v
    dsimp only [N_S]; exact_mod_cast hnat
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  let N_Seff : ℝ := ∏ v ∈ S_eff, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNSeff_ge1 : (1 : ℝ) ≤ N_Seff := by
    have hnat : 1 ≤ ∏ v ∈ S_eff, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ => hv_nat_ge1 v
    dsimp only [N_Seff]; exact_mod_cast hnat
  have hNSeff_pos : 0 < N_Seff := zero_lt_one.trans_le hNSeff_ge1
  let E_lam : ℝ := Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam)
  have hElam_ge1 : (1 : ℝ) ≤ E_lam := by
    dsimp only [E_lam]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (absoluteLogHeight_nonneg lam))
  let M_pet : ℝ := D_K ^ ((24 : ℝ) + ε) * E_lam * N_S ^ ((23 : ℝ) + ε)
  have hDK_pow_ge1 : (1 : ℝ) ≤ D_K ^ ((24 : ℝ) + ε) :=
    Real.one_le_rpow hDK_ge1 (by linarith)
  have hNS_pow_ge1 : (1 : ℝ) ≤ N_S ^ ((23 : ℝ) + ε) :=
    Real.one_le_rpow hNS_ge1 (by linarith)
  have hM_ge1 : (1 : ℝ) ≤ M_pet := by
    dsimp only [M_pet]
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ D_K ^ ((24 : ℝ) + ε) * E_lam * N_S ^ ((23 : ℝ) + ε) :=
          mul_le_mul (mul_le_mul hDK_pow_ge1 hElam_ge1 zero_le_one (zero_le_one.trans hDK_pow_ge1))
            hNS_pow_ge1 zero_le_one (mul_nonneg (zero_le_one.trans hDK_pow_ge1)
              (zero_le_one.trans hElam_ge1))
  have hNSeff_le :
      N_Seff ≤ N_S * Real.exp (2 * (d_max : ℝ) * absoluteLogHeight lam) := by
    have hsub_u : S_eff = S ∪ (sUnitSupport lam φ.hlam \ S) := by
      ext x; simp [S_eff]
    have hdisj : Disjoint S (sUnitSupport lam φ.hlam \ S) := Finset.disjoint_sdiff
    have heq_p :
        N_Seff =
          N_S * ∏ v ∈ sUnitSupport lam φ.hlam \ S,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [N_Seff, N_S]
      rw [hsub_u, Finset.prod_union hdisj]
    rw [heq_p]
    have hsd :
        (∏ v ∈ sUnitSupport lam φ.hlam \ S,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ∏ v ∈ sUnitSupport lam φ.hlam,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hnat :
          (∏ v ∈ sUnitSupport lam φ.hlam \ S, Ideal.absNorm v.maximalIdeal.asIdeal) ≤
            ∏ v ∈ sUnitSupport lam φ.hlam, Ideal.absNorm v.maximalIdeal.asIdeal :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset (fun v _ _ => hv_nat_ge1 v)
      exact_mod_cast hnat
    have hsupp := prod_absNorm_sUnitSupport_le_exp_height φ.hlam
    have hexp_d :
        Real.exp (2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam) ≤
          Real.exp (2 * (d_max : ℝ) * absoluteLogHeight lam) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnK_le zero_le_two)
          (absoluteLogHeight_nonneg lam))
    exact mul_le_mul_of_nonneg_left (hsd.trans (hsupp.trans hexp_d)) hNS_pos.le
  have hNSeff_pow_le :
      N_Seff ^ ((23 : ℝ) + ε) ≤ E_lam * N_S ^ ((23 : ℝ) + ε) := by
    calc
      N_Seff ^ ((23 : ℝ) + ε)
        ≤ (N_S * Real.exp (2 * (d_max : ℝ) * absoluteLogHeight lam)) ^ ((23 : ℝ) + ε) :=
          Real.rpow_le_rpow hNSeff_pos.le hNSeff_le (by linarith)
      _ = N_S ^ ((23 : ℝ) + ε) *
            (Real.exp (2 * (d_max : ℝ) * absoluteLogHeight lam)) ^ ((23 : ℝ) + ε) :=
          Real.mul_rpow hNS_pos.le (Real.exp_pos _).le
      _ = E_lam * N_S ^ ((23 : ℝ) + ε) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (N_S ^ _)]
          dsimp only [E_lam]; congr 2; ring
  have hDK_NSeff_le_M :
      D_K ^ ((24 : ℝ) + ε) * N_Seff ^ ((23 : ℝ) + ε) ≤ M_pet := by
    have h1 := mul_le_mul_of_nonneg_left hNSeff_pow_le (zero_le_one.trans hDK_pow_ge1)
    dsimp only [M_pet]; linarith
  have hinv_M :
      (∑ k ∈ Finset.Icc 2 4, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        C_inv * M_pet := by
    have h1 :
        C_inv * |(NumberField.discr K : ℝ)| ^ (((4 * (4 - 1) * (4 - 2) : ℕ) : ℝ) + ε) *
          (∏ v ∈ S_eff, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((4 * (4 - 1) * (4 - 2) - 1 : ℕ) : ℝ) + ε) =
        C_inv * (D_K ^ ((24 : ℝ) + ε) * N_Seff ^ ((23 : ℝ) + ε)) := by
      dsimp only [D_K, N_Seff]; norm_num; ring
    rw [h1] at hinv_le
    exact hinv_le.trans (mul_le_mul_of_nonneg_left hDK_NSeff_le_M hC_inv_pos.le)
  have hlogDK_le_M : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ M_pet := by
    have h1 : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
      div_le_self (Real.log_nonneg hDK_ge1) (by linarith)
    have h2 : Real.log D_K ≤ D_K := by
      have hs := Real.log_le_sub_one_of_pos hDK_pos; linarith
    have h3 : D_K ≤ D_K ^ ((24 : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one D_K]
      exact Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    have h4 : D_K ^ ((24 : ℝ) + ε) ≤ M_pet := by
      dsimp only [M_pet]
      calc
        D_K ^ ((24 : ℝ) + ε) = D_K ^ ((24 : ℝ) + ε) * 1 * 1 := by ring
        _ ≤ D_K ^ ((24 : ℝ) + ε) * E_lam * N_S ^ ((23 : ℝ) + ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hElam_ge1 (zero_le_one.trans hDK_pow_ge1))
              hNS_pow_ge1 zero_le_one
              (mul_nonneg (zero_le_one.trans hDK_pow_ge1) (zero_le_one.trans hElam_ge1))
    linarith
  have hcond_eff_le_M : siegelLogConductor S_eff ≤ M_pet := by
    have hsum_eq :
        (∑ v ∈ S_eff, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          Real.log N_Seff :=
      (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
    have h1 : siegelLogConductor S_eff ≤ Real.log N_Seff := by
      unfold siegelLogConductor
      rw [hsum_eq]
      exact div_le_self (Real.log_nonneg hNSeff_ge1) hd_ge1
    have h2 : Real.log N_Seff ≤ N_Seff := by
      have hs := Real.log_le_sub_one_of_pos hNSeff_pos; linarith
    have h3 : N_Seff ≤ N_Seff ^ ((23 : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one N_Seff]
      exact Real.rpow_le_rpow_of_exponent_le hNSeff_ge1 (by linarith)
    have h4 : N_Seff ^ ((23 : ℝ) + ε) ≤ M_pet := by
      calc
        N_Seff ^ ((23 : ℝ) + ε) = 1 * N_Seff ^ ((23 : ℝ) + ε) := (one_mul _).symm
        _ ≤ D_K ^ ((24 : ℝ) + ε) * N_Seff ^ ((23 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_right hDK_pow_ge1 (Real.rpow_nonneg hNSeff_pos.le _)
        _ ≤ M_pet := hDK_NSeff_le_M
    linarith
  have hfu_M : ∀ i : ℕ, absoluteLogHeight (f_u.coeff i) ≤ C_fu * M_pet := by
    intro i
    have hi := hfu_ht i
    have hl3_M : Real.log 3 ≤ Real.log 3 * M_pet := le_mul_of_one_le_right hl3 hM_ge1
    have hl2_M : Real.log 2 ≤ Real.log 2 * M_pet := le_mul_of_one_le_right hl2 hM_ge1
    dsimp only [C_fu]
    linarith
  have hlam_M : absoluteLogHeight lam ≤ M_pet := by
    have h1 : absoluteLogHeight lam ≤
        (46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam := by
      have hfac : (1 : ℝ) ≤ (46 + 2 * ε) * (d_max : ℝ) := by nlinarith
      nlinarith [absoluteLogHeight_nonneg lam]
    have h2 : (46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam ≤ E_lam := by
      dsimp only [E_lam]
      linarith [Real.add_one_le_exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam)]
    have h3 : E_lam ≤ M_pet := by
      dsimp only [M_pet]
      calc
        E_lam = 1 * E_lam * 1 := by ring
        _ ≤ D_K ^ ((24 : ℝ) + ε) * E_lam * N_S ^ ((23 : ℝ) + ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hDK_pow_ge1 (zero_le_one.trans hElam_ge1))
              hNS_pow_ge1 zero_le_one
              (mul_nonneg (zero_le_one.trans hDK_pow_ge1) (zero_le_one.trans hElam_ge1))
    linarith
  have hψu_a1_M : absoluteLogHeight ψ_u.a₁ ≤ (Real.log 4 + 2 * C_fu) * M_pet := by
    have hf2 := hfu_M 2
    have hf0 := hfu_M 0
    have hl4_M : Real.log 4 ≤ Real.log 4 * M_pet := le_mul_of_one_le_right hl4 hM_ge1
    linarith
  have ha1_std_M : absoluteLogHeight φ_std.a₁ ≤ C_coeff * M_pet := by
    rw [hstd_a1]
    have hm := absoluteLogHeight_mul_le (36 : K) ψ_u.a₁
    have hn36 : absoluteLogHeight (36 : K) ≤ Real.log 36 := by
      simpa using absoluteLogHeight_natCast_le (K := K) 36
    have hl36_M : Real.log 36 ≤ Real.log 36 * M_pet := le_mul_of_one_le_right hl36 hM_ge1
    have hextra :
        0 ≤ (Real.log 108 + Real.log 24 + C_fu + 1) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    dsimp only [C_coeff]; linarith
  have ha0_std_M : absoluteLogHeight φ_std.a₀ ≤ C_coeff * M_pet := by
    rw [hstd_a0, absoluteLogHeight_neg]
    have hm := absoluteLogHeight_mul_le (108 : K) (f_u.coeff 1)
    have hn108 : absoluteLogHeight (108 : K) ≤ Real.log 108 := by
      simpa using absoluteLogHeight_natCast_le (K := K) 108
    have hl108_M : Real.log 108 ≤ Real.log 108 * M_pet := le_mul_of_one_le_right hl108 hM_ge1
    have hf1 := hfu_M 1
    have hextra :
        0 ≤ (Real.log 36 + Real.log 24 + Real.log 4 + 2 * C_fu + 1) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    dsimp only [C_coeff]; linarith
  have hb0_div_M :
      absoluteLogHeight (lam⁻¹ * φ_std.b₀) ≤
        (Real.log 24 + Real.log 4 + 3 * C_fu) * M_pet := by
    rw [hstd_b0_div]
    have hm := absoluteLogHeight_mul_le (12 : K) (ψ_u.a₁ + f_u.coeff 2)
    have ha := PetscheCubicMap.absoluteLogHeight_add_le_two ψ_u.a₁ (f_u.coeff 2)
    have hn12 : absoluteLogHeight (12 : K) ≤ Real.log 12 := by
      simpa using absoluteLogHeight_natCast_le (K := K) 12
    have hl24_eq : Real.log (12 : ℝ) + Real.log 2 = Real.log 24 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hl24_M : Real.log 24 ≤ Real.log 24 * M_pet := le_mul_of_one_le_right hl24 hM_ge1
    have hf2 := hfu_M 2
    linarith
  have hb0_std_M : absoluteLogHeight φ_std.b₀ ≤ C_coeff * M_pet := by
    have hb_eq : φ_std.b₀ = lam * (lam⁻¹ * φ_std.b₀) := by
      rw [mul_inv_cancel_left₀ φ.hlam]
    rw [hb_eq]
    have hm := absoluteLogHeight_mul_le lam (lam⁻¹ * φ_std.b₀)
    have hextra : 0 ≤ (Real.log 108 + Real.log 36) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    dsimp only [C_coeff]; linarith
  have hb0_div_C : absoluteLogHeight (lam⁻¹ * φ_std.b₀) ≤ C_coeff * M_pet := by
    have hextra : 0 ≤ (Real.log 108 + Real.log 36 + 1) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    dsimp only [C_coeff]; linarith
  have hlam_C : absoluteLogHeight lam ≤ C_coeff * M_pet := by
    have hextra :
        0 ≤ (Real.log 108 + Real.log 36 + Real.log 24 + Real.log 4 + 3 * C_fu) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    dsimp only [C_coeff]; linarith
  have hC_le_pet : C_coeff * M_pet ≤ C_pet * M_pet := by
    have hextra :
        0 ≤ (35280 * (Real.log 48 + 3 * C_coeff) + Real.log 5040) * M_pet :=
      mul_nonneg (by positivity) (zero_le_one.trans hM_ge1)
    rw [hC_pet_def]; linarith
  have hmin_crit_M : φ.petscheLogMinCritDiscr ≤ C_pet * M_pet := by
    have h1 := PetscheCubicMap.petscheLogMinCritDiscr_le_height_of_nonpolar_integral
      hiso hstd_nonpolar
    have h2 := PetscheCubicMap.absoluteLogHeight_critDiscr_le_of_centered
      hstd_a2 hstd_b1 (mul_nonneg hC_coeff_pos.le (zero_le_one.trans hM_ge1))
      hlam_C ha1_std_M ha0_std_M hb0_std_M
    have hl48_M : Real.log 48 ≤ Real.log 48 * M_pet := le_mul_of_one_le_right hl48 hM_ge1
    have hl5040_M : Real.log 5040 ≤ Real.log 5040 * M_pet :=
      le_mul_of_one_le_right hl5040 hM_ge1
    have hcm_nn : 0 ≤ C_coeff * M_pet := mul_nonneg hC_coeff_pos.le (zero_le_one.trans hM_ge1)
    rw [hC_pet_def]
    linarith
  have hCpet_eq :
      C_pet * M_pet =
        C_pet * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
          Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) := by
    dsimp only [M_pet, D_K, E_lam, N_S]; ring
  refine ⟨φ_std, hiso, hstd_a2, hstd_b1, hstd_glob_part, hstd_nonpolar, ?_, ?_⟩
  · rw [← hCpet_eq]
    exact max_le
      (max_le (ha1_std_M.trans hC_le_pet) (ha0_std_M.trans hC_le_pet))
      (max_le (hb0_std_M.trans hC_le_pet) (hb0_div_C.trans hC_le_pet))
  · rw [← hCpet_eq]
    exact hmin_crit_M

/-- **Explicit-Constant Petsche Cubic Shafarevich Theorem on $\mathcal{F}_{3,\lambda}(K)$**
(effective, class-number-free and regulator-free refinement of Clayton Petsche, *Compos. Math.*
**148**(6), 2012, Theorem 1 for $d = 3$):
For every degree bound `d_max : ℕ` and `ε > 0`, with the explicit closed-form elementary constant
`explicitPetscheCubicConst d_max ε > 0` (independent of the class number $h_K$, $S$-class number
$h_S$, unit regulator $R_K$, and $|S|$), every cubic rational map $\phi \in \mathcal{F}_{3,\lambda}(K)$
(`[K : ℚ] ≤ d_max`, $\lambda \in K^\times$) having **critically separable good reduction outside $S$**
(`φ.HasCriticallySeparableGoodReductionOutside S`, requiring separability of critical points
**only**, with **no** assumption on critical values) is $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-isomorphic
to a centered standard-form model $\phi_{\mathrm{std}} \in \mathcal{F}_{3,\lambda}(K)$
($a_2 = b_1 = 0$) satisfying $(A_{\mathrm{std}}, \lambda^{-1} B_{\mathrm{std}}) \in \mathcal{O}_K[X]^2$
and explicit polynomial Weil height and minimal critical discriminant bounds in
$|\mathrm{discr}(K)|^{24 + \varepsilon}$, $\exp((46 + 2\varepsilon) d_{\max} h(\lambda))$, and
$(\prod_{v \in S} N(v))^{23 + \varepsilon}$. -/
theorem petsche_cubic_effective_shafarevich
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ {K : Type u} [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d_max →
      ∀ (S : Finset (FinitePlace K)) {lam : K} (φ : PetscheCubicMap K lam),
        φ.HasCriticallySeparableGoodReductionOutside S →
        ∃ φ_std : PetscheCubicMap K lam,
          PetscheCubicMap.AutInfIsom φ φ_std ∧
          φ_std.a₂ = 0 ∧
          φ_std.b₁ = 0 ∧
          (∀ v : FinitePlace K,
            v φ_std.a₁ ≤ 1 ∧ v φ_std.a₀ ≤ 1 ∧ v (lam⁻¹ * φ_std.b₀) ≤ 1) ∧
          (∀ v : FinitePlace K, v lam ≤ 1 → φ_std.IsIntegralAtPlace v) ∧
          max (max (absoluteLogHeight φ_std.a₁) (absoluteLogHeight φ_std.a₀))
            (max (absoluteLogHeight φ_std.b₀) (absoluteLogHeight (lam⁻¹ * φ_std.b₀))) ≤
            explicitPetscheCubicConst d_max ε *
              |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
              Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) ∧
          φ.petscheLogMinCritDiscr ≤
            explicitPetscheCubicConst d_max ε *
              |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
              Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) :=
  fun {_} _ _ hdeg S {_} φ hgood =>
    petsche_cubic_effective_shafarevich_core.{u} d_max hε hdeg S φ fun v hv _ => hgood v hv

/-- **Petsche's Theorem 1 for $d = 3$: Constructive Northcott Finiteness of
$\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-Isomorphism Classes on $\mathcal{F}_{3,\lambda}(K)$**
(Petsche, *Compos. Math.* **148**(6), 2012, Theorem 1, p. 4):
For every number field $K$, finite set of places $S$ of $K$, and nonzero multiplier $\lambda \in K^\times$,
there exists a finite set `RepSet : Finset (PetscheCubicMap K lam)` of centered standard-form
representatives bounded in coordinate Weil height by `explicitPetscheCubicConst [K : ℚ] 1 * ...`
such that every $\phi \in \mathcal{F}_{3,\lambda}(K)$ with critically separable good reduction
outside $S$ is $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-isomorphic to a representative in `RepSet`. -/
theorem finite_autInf_isom_classes_petsche_cubic
    (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (lam : K) :
    ∃ RepSet : Finset (PetscheCubicMap K lam),
      (∀ ψ ∈ RepSet,
        ψ.a₂ = 0 ∧
        ψ.b₁ = 0 ∧
        ∀ i : Fin 5,
          absoluteLogHeight (ψ.coordVec i) ≤
            explicitPetscheCubicConst (Module.finrank ℚ K) 1 *
              |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + 1) *
              Real.exp ((46 + 2 * (1 : ℝ)) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + 1)) ∧
      ∀ φ : PetscheCubicMap K lam,
        φ.HasCriticallySeparableGoodReductionOutside S →
        ∃ φ_std ∈ RepSet, PetscheCubicMap.AutInfIsom φ φ_std := by
  let C_pet : ℝ := explicitPetscheCubicConst (Module.finrank ℚ K) 1
  have hC_pos : 0 < C_pet := explicitPetscheCubicConst_pos (Module.finrank ℚ K) 1
  let B_ht : ℝ :=
    C_pet * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + 1) *
      Real.exp ((46 + 2 * (1 : ℝ)) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam) *
      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + 1)
  have hB_nn : 0 ≤ B_ht := by
    have hD_nn : 0 ≤ |(NumberField.discr K : ℝ)| := abs_nonneg _
    have hN_nn : 0 ≤ ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [B_ht]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hD_nn _)) (Real.exp_pos _).le)
      (Real.rpow_nonneg hN_nn _)
  have hS_coord : { x : K | absoluteLogHeight x ≤ B_ht }.Finite := by
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hsub : { x : K | absoluteLogHeight x ≤ B_ht } ⊆
        { x : K | Height.logHeight₁ x ≤ B_ht * (Module.finrank ℚ K : ℝ) } := by
      intro x hx
      unfold absoluteLogHeight at hx
      exact (div_le_iff₀ hnK_pos).mp hx
    exact (NumberField.finite_setOfPred_logHeight₁_le K
      (B_ht * (Module.finrank ℚ K : ℝ))).subset hsub
  have hS_vec :
      { v : Fin 5 → K | ∀ i : Fin 5, absoluteLogHeight (v i) ≤ B_ht }.Finite := by
    have heq :
        { v : Fin 5 → K | ∀ i : Fin 5, absoluteLogHeight (v i) ≤ B_ht } =
          Set.pi Set.univ (fun _ => { x : K | absoluteLogHeight x ≤ B_ht }) := by
      ext v; simp
    rw [heq]
    exact Set.Finite.pi fun _ => hS_coord
  let Cand : Set (PetscheCubicMap K lam) :=
    { ψ : PetscheCubicMap K lam |
      ψ.a₂ = 0 ∧ ψ.b₁ = 0 ∧
      ∀ i : Fin 5, absoluteLogHeight (ψ.coordVec i) ≤ B_ht }
  have hCand_fin : Cand.Finite := by
    refine Set.Finite.of_finite_image (f := PetscheCubicMap.coordVec) ?_
      (PetscheCubicMap.coordVec_injective.injOn)
    refine hS_vec.subset ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ.2.2
  refine ⟨hCand_fin.toFinset, ?_, ?_⟩
  · intro ψ hmem
    exact hCand_fin.mem_toFinset.mp hmem
  · intro φ hgood
    obtain ⟨φ_std, hiso, ha2, hb1, _, _, hmax_le, _⟩ :=
      petsche_cubic_effective_shafarevich.{u} (Module.finrank ℚ K) (ε := 1) zero_lt_one
        le_rfl S φ hgood
    refine ⟨φ_std, hCand_fin.mem_toFinset.mpr ⟨ha2, hb1, fun i => ?_⟩, hiso⟩
    fin_cases i
    · simp only [PetscheCubicMap.coordVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ha2,
        absoluteLogHeight_zero]
      exact hB_nn
    · simp only [PetscheCubicMap.coordVec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans hmax_le
    · simp only [PetscheCubicMap.coordVec, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hmax_le
    · change absoluteLogHeight φ_std.b₁ ≤ B_ht
      rw [hb1, absoluteLogHeight_zero]; exact hB_nn
    · change absoluteLogHeight φ_std.b₀ ≤ B_ht
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_le

/-- **Unconditional Intrinsic Radical-Norm Bound on `petscheLogMinCritDiscr`**
(contrast with Clayton Petsche, *Compos. Math.* **148**(6), 2012, Conjecture 1, p. 19):
For every degree bound `d_max : ℕ` and `ε > 0`, with the explicit closed-form elementary constant
`explicitPetscheCubicConst d_max ε > 0` (class-number-free and regulator-free), for **every**
number field $K$ (`[K : ℚ] ≤ d_max`), **every** nonzero multiplier $\lambda \in K^\times$, and
**every** cubic rational map $\phi \in \mathcal{F}_{3,\lambda}(K)$, the degree-normalized
**logarithmic** minimal critical discriminant
$\frac{1}{[K : \mathbb{Q}]} \log \mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))$ is bounded polynomially
in terms of $\phi$'s **intrinsic** radical norm
$\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi))) =
\prod_{v \in \mathrm{petscheCritSepBadPlaces}(\phi)} N(v)$
(yielding an exponential bound on non-logarithmic $\mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))$,
analogous to von Känel's 2014 hyperelliptic minimal-discriminant bound, whereas Petsche's open
Conjecture 1 asks for a linear-in-log bound on `petscheLogMinCritDiscr φ`):
$$\mathrm{petscheLogMinCritDiscr}(\phi) \le \mathrm{explicitPetscheCubicConst}(d_{\max}, \varepsilon)
  \cdot |\mathrm{discr}(K)|^{24 + \varepsilon}
  \cdot \exp((46 + 2\varepsilon) d_{\max} h(\lambda)) \cdot
  \left(\prod_{v \in \mathrm{petscheCritSepBadPlaces}(\phi)} N(v)\right)^{23 + \varepsilon}.$$ -/
theorem petsche_cubic_logMinCritDiscr_bound
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ {K : Type u} [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d_max →
      ∀ {lam : K} (φ : PetscheCubicMap K lam),
        φ.petscheLogMinCritDiscr ≤
          explicitPetscheCubicConst d_max ε *
            |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
            (∏ v ∈ φ.petscheCritSepBadPlaces,
              (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) := by
  intro K _ _ hdeg lam φ
  have hnp :
      ∀ v : FinitePlace K, v ∉ φ.petscheCritSepBadPlaces → v lam = 1 →
        φ.HasCriticallySeparableGoodReductionAt v := by
    intro v hv_not_bad hv_lam
    have hv_not_pol : v ∉ PetscheCubicMap.petschePolarPlaces lam φ.hlam :=
      (PetscheCubicMap.notMem_petschePolarPlaces_iff φ.hlam v).mpr hv_lam.le
    by_contra hbad
    exact hv_not_bad ((φ.mem_petscheCritSepBadPlaces_iff v).mpr ⟨hv_not_pol, hbad⟩)
  obtain ⟨_, _, _, _, _, _, _, hcrit_le⟩ :=
    petsche_cubic_effective_shafarevich_core.{u} d_max hε hdeg φ.petscheCritSepBadPlaces φ hnp
  exact hcrit_le

end TruthMines.EffectiveDynamicalShafarevich

end
