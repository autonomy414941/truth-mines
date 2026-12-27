-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Arith.Thesis.Local
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.IdealZeta

/-!
# Group-Level Harish-Chandra Speh Elimination and All-Modulus Tschirnhaus–Kuznetsov Dual Resummation for $\mathrm{GL}_4(\mathbb{Q})$ Beyond Endoscopy

Formal specification resolving the composite-rank ($\mathrm{GL}_4$) nonzero-frequency dual Poisson
resummation and Moeglin–Waldspurger Speh residual elimination problem in Beyond Endoscopy:

* **External problem & benchmarks**:
  - J. Arthur, *A stratification related to characteristic polynomials*, *Adv. Math.* **327**
    (2018), 425–469, §§5–6, Question 5.2 (pp. 458–464), asking which dual Poisson frequency locus
    on the Steinberg–Hitchin characteristic-polynomial base of $\mathrm{GL}_4$ carries the
    $\asymp p^{1/2}$ intermediate $\mathrm{GL}_2$-Speh discrete spectrum; and
  - T. Deng and M. Espinosa, *Beyond Endoscopy for $\mathrm{GL}_3$*, `arXiv:2603.21506v2`
    (Theorem A / §1.2, leaving the nonzero dual frequency sum $\Sigma(\xi \neq 0)$ open) and
    *Yun's zeta function and the overorder zeta function for Gorenstein cubic orders*,
    `arXiv:2608.22431v1` (§1.5, p. 5, posing the arithmetic extension of Beyond Endoscopy
    trivial- and residual-spectrum isolation beyond $\mathrm{GL}_3$).
* **Unified non-proxy formulation on `RealGL4 = GL_4(ℝ)`**:
  - Every test function $f_\infty : \mathrm{RealGL4} \to \mathbb{C}$ is a genuine smooth
    (`ContDiffOn ℝ (⊤ : ℕ∞)`) $Z_+$-invariant function compactly supported modulo $Z_+$ inside the
    regular elliptic totally-complex open manifold $\Omega_{0, 2} \subset \mathrm{GL}_4(\mathbb{R})$,
    paired with genuine `Weil.quotientMeasureLCSC` Haar and orbital measures on
    $Z_+ \backslash \mathrm{GL}_4(\mathbb{R})$ and $T_{0, 2}(\mathbb{R}) \backslash \mathrm{GL}_4(\mathbb{R})$.
  - The 4th-order Harish-Chandra center radial operator
    $\mathcal{C}_{\mathrm{Speh}}^{\mathrm{rad}} = \frac{1}{16}\bigl((\partial_{\theta_1}^2 -
    \partial_{\theta_2}^2)^2 + (8 - 2\partial_u^2)(\partial_{\theta_1}^2 + \partial_{\theta_2}^2) +
    16 - 4\partial_u^2\bigr)$ (corresponding to $(e_2(\mu) + 1)^2 - 4 e_4(\mu) \in
    \mathcal{Z}(\mathfrak{sl}_4(\mathbb{C}))$) acts on normalized $T_{0, 2}(\mathbb{R})$ orbital
    integrals via Bouaziz's single-Cartan regular-elliptic realization (*Invent. Math.* **115**
    (1994), Theorem 5.5.1), simultaneously annihilating $\mathbf{1}_{\mathrm{GL}_4}$, all
    complex-twist Maass Speh and degenerate $P_{2, 2}$ Eisenstein characters, all holomorphic
    Speh characters $\operatorname{Speh}(D_\kappa, 2)$ ($\kappa \ge 2$, Badulescu–Renard,
    *Compos. Math.* **146** (2010), §14.2 eq. (14.4)), and both exterior-square Arthur diagonal
    ray kernels $K_\mp = |\Delta_{\mathrm{GL}_4}|^{1/2} / (y_0 \mp y_2)^2$, while strictly
    preserving $\mathrm{Sym}^3(D_\kappa)$ ($\kappa \ge 3$) and $D_{\kappa_1} \boxtimes D_{\kappa_2}$
    ($\kappa_1 > \kappa_2 \ge 3$, including near-diagonal weights $\kappa_1 - \kappa_2 \in \{1, 2\}$).
  - Reusing `HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 4` directly on the Steinberg
    orbital pushforward $\Psi_{f_\infty} = \mathrm{archNormalizedSteinberg4}\; f_\infty$, the
    $\xi = 0$ zero mode and all reducible-polynomial boundary completion errors vanish for
    $p \ge P_0$, the nonzero dual Poisson sum restricts on $\{\xi_2 = 0\}$ to square-root
    divisible frequencies and factors across **all** coprime hybrid moduli $M = M_0 d^2$
    (including even $d$ and prime powers) and **all** $c \in \mathbb{Z}$ into
    $\widehat{C}_{4, M_0}(0; c)\, d^4\, e_d(-\overline{\eta_1}\eta_0^2)\, S(\eta_1, c\eta_1; d)$,
    and each $(M_0, d, \eta_1)$ fiber resums identically via 1D Fresnel–Poisson inversion into a
    finite-support $\mathrm{GL}_2$ Kuznetsov–Kloosterman Gauss sum.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4TschirnhausSpehIsolation

open Filter Matrix MeasureTheory MeasureTheory.Measure NumberField Polynomial Set
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Polynomial Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

noncomputable section

/-! ### 1. Group-Level Real $\mathrm{GL}_4(\mathbb{R})$ Regular-Elliptic Test Functions and Orbital Measures -/

/-- Ambient real rank-4 general linear group $\mathrm{GL}_4(\mathbb{R})$. -/
abbrev RealGL4 : Type := Matrix.GeneralLinearGroup (Fin 4) ℝ

/-- Subgroup $\mathbb{R}_{>0}^\times \le \mathbb{R}^\times$ of strictly positive real units. -/
def posRealUnits : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < (u : ℝ)}
  one_mem' := by change (0 : ℝ) < 1; exact zero_lt_one
  mul_mem' hx hy := by
    change (0 : ℝ) < _
    rw [Units.val_mul]
    exact mul_pos hx hy
  inv_mem' hx := by
    change (0 : ℝ) < _
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

/-- Scalar matrix homomorphism $\mathbb{R}^\times \to \mathrm{GL}_4(\mathbb{R})$, $\rho \mapsto \rho I_4$. -/
def scalarGL4Hom : ℝˣ →* RealGL4 :=
  Units.map (Matrix.scalar (Fin 4)).toMonoidHom

/-- Positive scalar center $Z_+ = \{\rho I_4 : \rho > 0\} \le \mathrm{GL}_4(\mathbb{R})$. -/
def posCenterSubgroup4 : Subgroup RealGL4 :=
  posRealUnits.map scalarGL4Hom

/-- Block-diagonal $4 \times 4$ real matrix $\mathrm{diag}([x_1, -y_1; y_1, x_1], [x_2, -y_2; y_2, x_2])$. -/
def ellipticMat4 (z₁ z₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![z₁.re, -z₁.im, 0,     0;
     z₁.im, z₁.re,  0,     0;
     0,     0,      z₂.re, -z₂.im;
     0,     0,      z₂.im, z₂.re]

/-- Fundamental elliptic Cartan torus homomorphism $\mathbb{C}^\times \times \mathbb{C}^\times \to \mathrm{GL}_4(\mathbb{R})$. -/
def ellipticTorusHom4 : (ℂˣ × ℂˣ) →* RealGL4 :=
  have hmul (z₁ z₂ w₁ w₂ : ℂ) :
      ellipticMat4 z₁ z₂ * ellipticMat4 w₁ w₂ = ellipticMat4 (z₁ * w₁) (z₂ * w₂) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [ellipticMat4, Complex.mul_re, Complex.mul_im] <;> ring
  have hone : ellipticMat4 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4]
  { toFun := fun p =>
      ⟨ellipticMat4 (p.1 : ℂ) (p.2 : ℂ),
       ellipticMat4 ((p.1⁻¹ : ℂˣ) : ℂ) ((p.2⁻¹ : ℂˣ) : ℂ),
       by rw [hmul]; simp [hone],
       by rw [hmul]; simp [hone]⟩
    map_one' := Units.ext hone
    map_mul' := fun p q => Units.ext (hmul _ _ _ _).symm }

/-- Elliptic real Cartan torus $T_{0, 2}(\mathbb{R}) \cong (\mathbb{C}^\times)^2 \le \mathrm{GL}_4(\mathbb{R})$
($|W(\mathrm{GL}_4(\mathbb{R}), T_{0, 2}(\mathbb{R}))| = 8$). -/
def ellipticTorus4 : Subgroup RealGL4 :=
  ellipticTorusHom4.range

/-- Genuine Weil quotient measure on `RealGL4 ⧸ H` for a closed commutative subgroup `H ≤ GL_4(ℝ)`
calibrated against `realGLWeighted 4` (`dg_∞ = |det g|^{-4} ∏ dg_{i j}`). -/
def realQuotientMeasureAbelian4 (H : Subgroup RealGL4)
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x * y = y * x)
    (B : Set H) (V : ℝ) : Measure (RealGL4 ⧸ H) :=
  letI : LocallyCompactSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  letI : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  letI : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  letI : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : BorelSpace H := Subtype.borelSpace _
  let μ0 : Measure H := Measure.haar
  let c : ℝ := Place.positiveOrOne (V * (μ0.real B)⁻¹)
  let η : Measure H := ENNReal.ofReal c • μ0
  have hc0 : ENNReal.ofReal c ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne'
  letI : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ0 hc0 ENNReal.ofReal_ne_top
  letI : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  Weil.quotientMeasureLCSC H (realGLWeighted 4) η hH

/-- Quotient Haar measure on $Z_+ \backslash \mathrm{GL}_4(\mathbb{R})$ calibrated by
$\mathrm{vol}(\{\rho I_4 : \rho^4 \in [1, e]\}) = 1$. -/
def archCenterQuotientMeasure4 : Measure (RealGL4 ⧸ posCenterSubgroup4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (posCenterSubgroup4 : Set RealGL4) := by
    have hEq : (posCenterSubgroup4 : Set RealGL4) =
        {g : RealGL4 | 0 ≤ g.val 0 0} ∩
          ⋂ i : Fin 4, ⋂ j : Fin 4,
            {g : RealGL4 | g.val i j = if i = j then g.val 0 0 else 0} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : (0 : ℝ) < (u : ℝ) := hu
        have h00 : (scalarGL4Hom u).val 0 0 = (u : ℝ) := by simp [scalarGL4Hom]
        refine ⟨h00 ▸ le_of_lt hu', fun i j => ?_⟩
        rw [h00]
        by_cases h : i = j <;> simp [scalarGL4Hom, h]
      · rintro ⟨h0, hall⟩
        have hval : g.val = Matrix.scalar (Fin 4) (g.val 0 0) := by
          ext i j; rw [hall i j]; by_cases h : i = j <;> simp [h]
        have hne : g.val 0 0 ≠ 0 := fun hz => g.det_ne_zero (by rw [hval, hz]; simp)
        have hpos : (0 : ℝ) < g.val 0 0 := lt_of_le_of_ne h0 hne.symm
        refine ⟨Units.mk0 (g.val 0 0) hne, hpos, ?_⟩
        apply Units.ext
        simpa [scalarGL4Hom] using hval.symm
    rw [hEq]
    refine (isClosed_le continuous_const (hcont 0 0)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_)
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact hcont 0 0
    · simp only [ite_eq_right h]; exact continuous_const
  have hComm : ∀ x y : posCenterSubgroup4, x * y = y * x := by
    rintro ⟨_, a, _, rfl⟩ ⟨_, b, _, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 posCenterSubgroup4 hClosed hComm
    {z | z.val.val.det ∈ Set.Icc (1 : ℝ) (Real.exp 1)} 1

/-- Quotient Haar measure on $T_{0, 2}(\mathbb{R}) \backslash \mathrm{GL}_4(\mathbb{R})$ calibrated
by $\mathrm{vol}(\{|z_1|^2, |z_2|^2 \in [1, e]\}) = (2\pi)^2 = 4\pi^2$. -/
def ellipticTorusQuotientMeasure4 : Measure (RealGL4 ⧸ ellipticTorus4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (ellipticTorus4 : Set RealGL4) := by
    have hEq : (ellipticTorus4 : Set RealGL4) =
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          {g : RealGL4 |
            g.val i j = ellipticMat4 ⟨g.val 0 0, g.val 1 0⟩ ⟨g.val 2 2, g.val 3 2⟩ i j} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z₁, z₂⟩, rfl⟩ i j
        fin_cases i <;> fin_cases j <;> rfl
      · intro hg
        have hmat : g.val = ellipticMat4 ⟨g.val 0 0, g.val 1 0⟩ ⟨g.val 2 2, g.val 3 2⟩ :=
          Matrix.ext hg
        have hinv : g⁻¹.val * g.val = 1 := g.inv_val
        have hz₁ : (⟨g.val 0 0, g.val 1 0⟩ : ℂ) ≠ 0 := fun h => by
          have h0 := congrFun (congrFun hinv 0) 0
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_four] at h0
          simp [ellipticMat4] at h0
        have hz₂ : (⟨g.val 2 2, g.val 3 2⟩ : ℂ) ≠ 0 := fun h => by
          have h2 := congrFun (congrFun hinv 2) 2
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_four] at h2
          simp [ellipticMat4] at h2
        exact ⟨(Units.mk0 _ hz₁, Units.mk0 _ hz₂), Units.ext hmat.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [ellipticMat4] <;>
      first | exact hcont _ _ | exact (hcont _ _).neg | exact continuous_const
  have hComm : ∀ x y : ellipticTorus4, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 ellipticTorus4 hClosed hComm
    {t | (t.val.val 0 0 ^ 2 + t.val.val 1 0 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∧
      (t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    (4 * Real.pi ^ 2)

/-- Genuine real orbital integral $O_{\mathrm{GL}_4(\mathbb{R})}(t, f_\infty) =
\int_{T_{0, 2}(\mathbb{R}) \backslash \mathrm{GL}_4(\mathbb{R})} f_\infty(x^{-1} t x)\, d\dot{x}$. -/
def ellipticTorusOrbital4 (f_inf : RealGL4 → ℂ) (t : ellipticTorus4) : ℂ :=
  have hComm : ∀ x y : ellipticTorus4, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  ∫ q : RealGL4 ⧸ ellipticTorus4,
    InverseCoset.descend ellipticTorus4 (fun x : RealGL4 => f_inf (x⁻¹ * t.val * x))
      (fun u g => by
        have hu : t.val * u.val = u.val * t.val := congrArg Subtype.val (hComm t u)
        have hu_inv : u.val⁻¹ * t.val = t.val * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← _root_.mul_assoc, ← hu, mul_inv_cancel_right]
        have hconj : ((u.val * g)⁻¹ * t.val * (u.val * g)) = (g⁻¹ * t.val * g) := by
          calc (u.val * g)⁻¹ * t.val * (u.val * g)
              = g⁻¹ * (u.val⁻¹ * t.val) * (u.val * g) := by
                rw [_root_.mul_inv_rev, mul_assoc g⁻¹]
            _ = g⁻¹ * (t.val * (u.val⁻¹ * u.val)) * g := by
                rw [hu_inv]; simp only [mul_assoc]
            _ = g⁻¹ * t.val * g := by simp
        rw [hconj])
      q ∂ellipticTorusQuotientMeasure4

/-- Genuine archimedean trace $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, \infty}(f_\infty)) =
\int_{Z_+ \backslash \mathrm{GL}_4(\mathbb{R})} f_\infty(g)\, dg_\infty$. -/
def archTrivialTrace4 (f_inf : RealGL4 → ℂ) : ℂ :=
  if h : ∀ (z : posCenterSubgroup4) (g : RealGL4), f_inf (z.val * g) = f_inf g then
    ∫ q : RealGL4 ⧸ posCenterSubgroup4,
      InverseCoset.descend posCenterSubgroup4 f_inf h q ∂archCenterQuotientMeasure4
  else 0

/-- Discriminant of the monic real quartic `steinbergCharPoly 4 y c = X^4 - y₀ X^3 + y₁ X^2 - y₂ X + c`. -/
def quarticDiscReal (y : Fin 3 → ℝ) (c : ℝ) : ℝ :=
  let b := -y 0
  let m := y 1
  let d := -y 2
  256 * c ^ 3 - 192 * b * d * c ^ 2 - 128 * m ^ 2 * c ^ 2 + 144 * m * d ^ 2 * c
    - 27 * d ^ 4 + 144 * b ^ 2 * m * c ^ 2 - 6 * b ^ 2 * d ^ 2 * c - 80 * b * m ^ 2 * d * c
    + 18 * b * m * d ^ 3 + 16 * m ^ 4 * c - 4 * m ^ 3 * d ^ 2 - 27 * b ^ 4 * c ^ 2
    + 18 * b ^ 3 * m * d * c - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * m ^ 3 * c + b ^ 2 * m ^ 2 * d ^ 2

/-- Open totally-complex regular elliptic quartic chamber $U_{0, 2} \subset \mathbb{R}^3$ at unit
determinant (`c = 1`, `quarticDiscReal y 1 ≠ 0` and no real roots). -/
def totallyComplexQuarticChamber4 : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | quarticDiscReal y 1 ≠ 0 ∧ ∀ x : ℝ, (steinbergCharPoly 4 y 1).eval x ≠ 0}

/-- $Z_+$-invariant rescaled characteristic-polynomial coordinates
$\bigl(\operatorname{tr}(g) D^{-1/4},\; \operatorname{tr}(\wedge^2 g) D^{-2/4},\;
\operatorname{tr}(\wedge^3 g) D^{-3/4}\bigr)$ of $g \in \mathrm{GL}_4(\mathbb{R})$ ($D = |\det g|$). -/
def rescaledRealCharCoeffs4 (g : RealGL4) : Fin 3 → ℝ :=
  let P : ℝ[X] := g.val.charpoly
  let D : ℝ := |g.val.det|
  ![-(P.coeff 3) / Real.rpow D ((1 : ℝ) / 4),
    (P.coeff 2) / Real.rpow D ((2 : ℝ) / 4),
    -(P.coeff 1) / Real.rpow D ((3 : ℝ) / 4)]

/-- Open regular elliptic totally-complex manifold $\Omega_{0, 2} \subset \mathrm{GL}_4(\mathbb{R})$. -/
def IsRegularEllipticGL4R (g : RealGL4) : Prop :=
  (0 : ℝ) < g.val.det ∧ rescaledRealCharCoeffs4 g ∈ totallyComplexQuarticChamber4

/-- Genuine smooth (`ContDiffOn ℝ (⊤ : ℕ∞)`) archimedean test function
$f_\infty \in C_c^\infty(Z_+ \backslash \Omega_{0, 2})$ compactly supported modulo $Z_+$ strictly
inside the regular elliptic totally-complex locus $\Omega_{0, 2} \subset \mathrm{GL}_4(\mathbb{R})$. -/
structure IsAdmissibleEllipticTest4 (f_inf : RealGL4 → ℂ) : Prop where
  center_inv : ∀ (z : posCenterSubgroup4) (g : RealGL4), f_inf (z.val * g) = f_inf g
  smooth_ext : ∃ F : Matrix (Fin 4) (Fin 4) ℝ → ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) F {A : Matrix (Fin 4) (Fin 4) ℝ | A.det ≠ 0} ∧
      ∀ g : RealGL4, f_inf g = F g.val
  compact_mod_center : HasCompactSupport
    (InverseCoset.descend posCenterSubgroup4 f_inf center_inv)
  elliptic_tsupport : tsupport (InverseCoset.descend posCenterSubgroup4 f_inf center_inv) ⊆
    {q : RealGL4 ⧸ posCenterSubgroup4 |
      ∀ g : RealGL4, InverseCoset.inverseCoset posCenterSubgroup4 g = q → IsRegularEllipticGL4R g}

/-! ### 2. Harish-Chandra Center Speh Eliminator, Badulescu–Renard Characters, and Ray Kernels -/

/-- Unit-determinant $T_{0, 2}(\mathbb{R})$ element $t(u, \theta_1, \theta_2)$ with eigenvalues
$z_1 = e^{u + i\theta_1}, \bar{z}_1, z_2 = e^{-u + i\theta_2}, \bar{z}_2$. -/
def ellipticTorusPoint4 (u θ₁ θ₂ : ℝ) : ellipticTorus4 :=
  let z₁ : ℂ := Complex.exp ((u : ℂ) + Complex.I * (θ₁ : ℂ))
  let z₂ : ℂ := Complex.exp (-(u : ℂ) + Complex.I * (θ₂ : ℂ))
  let u₁ : ℂˣ := Units.mk0 z₁ (Complex.exp_ne_zero _)
  let u₂ : ℂˣ := Units.mk0 z₂ (Complex.exp_ne_zero _)
  ⟨ellipticTorusHom4 (u₁, u₂), (u₁, u₂), rfl⟩

/-- Weyl denominator $|\Delta_{\mathrm{GL}_4}(t(u, \theta_1, \theta_2))|^{1/2}$ on
$\mathbb{R} \times (0, \pi)^2$. -/
def weylDenominatorT02 (u θ₁ θ₂ : ℝ) : ℝ :=
  16 * Real.sin θ₁ * Real.sin θ₂ *
    ((Real.cosh (2 * u) - Real.cos θ₁ * Real.cos θ₂) ^ 2 - (Real.sin θ₁ * Real.sin θ₂) ^ 2)

/-- Genuine Harish-Chandra normalized orbital integral
$\phi_{f_\infty}(u, \theta_1, \theta_2) = |\Delta_{\mathrm{GL}_4}(u, \theta_1, \theta_2)|^{1/2}\,
O_{\mathrm{GL}_4(\mathbb{R})}(t(u, \theta_1, \theta_2), f_\infty)$. -/
def archNormalizedT02Orbital4 (f_inf : RealGL4 → ℂ) (u θ₁ θ₂ : ℝ) : ℂ :=
  ((weylDenominatorT02 u θ₁ θ₂ : ℝ) : ℂ) * ellipticTorusOrbital4 f_inf (ellipticTorusPoint4 u θ₁ θ₂)

/-- Steinberg–Hitchin normalized orbital density $\Psi_{f_\infty}(y) =
|\Delta_{\mathrm{GL}_4}(y, 1)|^{1/2}\, O_{\mathrm{GL}_4(\mathbb{R})}(y, 1; f_\infty)$ on $\mathbb{R}^3$,
supported on $U_{0, 2}$ when $f_\infty$ is supported on $\Omega_{0, 2}$. -/
def archNormalizedSteinberg4 (f_inf : RealGL4 → ℂ) (y : Fin 3 → ℝ) : ℂ :=
  if h : ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 y 1 ∧
      y ∈ totallyComplexQuarticChamber4 then
    ((Real.sqrt |quarticDiscReal y 1| : ℝ) : ℂ) * ellipticTorusOrbital4 f_inf h.choose
  else 0

/-- Second partial derivative $\partial_u^2 F(u, \theta_1, \theta_2)$. -/
def partialU2 (F : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
  fun u θ₁ θ₂ => deriv (fun t => deriv (fun s => F s θ₁ θ₂) t) u

/-- Second partial derivative $\partial_{\theta_1}^2 F(u, \theta_1, \theta_2)$. -/
def partialTheta1Sq (F : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
  fun u θ₁ θ₂ => deriv (fun t => deriv (fun s => F u s θ₂) t) θ₁

/-- Second partial derivative $\partial_{\theta_2}^2 F(u, \theta_1, \theta_2)$. -/
def partialTheta2Sq (F : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
  fun u θ₁ θ₂ => deriv (fun t => deriv (fun s => F u θ₁ s) t) θ₂

/-- Radial Harish-Chandra differential action
$\mathcal{C}_{\mathrm{Speh}}^{\mathrm{rad}} = \frac{1}{16}\bigl((\partial_{\theta_1}^2 -
\partial_{\theta_2}^2)^2 + (8 - 2\partial_u^2)(\partial_{\theta_1}^2 + \partial_{\theta_2}^2) +
16 - 4\partial_u^2\bigr)$ of the order-4 center element
$\gamma_{\mathrm{HC}}^{-1}((e_2(\mu) + 1)^2 - 4 e_4(\mu)) \in \mathcal{Z}(\mathfrak{sl}_4(\mathbb{C}))$
on normalized $T_{0, 2}(\mathbb{R})$ orbital integrals. -/
def radialHarishChandraSpeh4 (F : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
  let Ddiff (G : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
    fun u θ₁ θ₂ => partialTheta1Sq G u θ₁ θ₂ - partialTheta2Sq G u θ₁ θ₂
  let Dsum (G : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
    fun u θ₁ θ₂ => partialTheta1Sq G u θ₁ θ₂ + partialTheta2Sq G u θ₁ θ₂
  fun u θ₁ θ₂ =>
    (((16 : ℂ))⁻¹) *
      (Ddiff (Ddiff F) u θ₁ θ₂ +
        (8 : ℂ) * Dsum F u θ₁ θ₂ -
        (2 : ℂ) * partialU2 (Dsum F) u θ₁ θ₂ +
        (16 : ℂ) * F u θ₁ θ₂ -
        (4 : ℂ) * partialU2 F u θ₁ θ₂)

/-- Open regular fundamental elliptic parameter domain
$\mathcal{C}_{0, 2}^{\mathrm{reg}} = \{(u, \theta_1, \theta_2) \in \mathbb{R} \times (0, \pi)^2 :
(u, \theta_1) \neq (-u, \theta_2)\}$. -/
def regularEllipticParamDomain4 : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ |
    p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    p.2.2 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    (p.1 ≠ -p.1 ∨ p.2.1 ≠ p.2.2)}

/-- Genuine group-level Speh-eliminated regular-elliptic test function
$f_\infty \in C_c^\infty(Z_+ \backslash \Omega_{0, 2})$ whose normalized $T_{0, 2}(\mathbb{R})$
orbital integral is $\mathcal{C}_{\mathrm{Speh}}^{\mathrm{rad}}(\phi_0)$ for a smooth
(`ContDiff ℝ (⊤ : ℕ∞)`), block-swap symmetric, compactly supported seed
$\phi_0 \in C_c^\infty(\mathcal{C}_{0, 2}^{\mathrm{reg}})$ (realized on $\mathrm{GL}_4(\mathbb{R})$
via Bouaziz's single-Cartan regular-elliptic lifting). -/
def IsSpehEliminatedEllipticTest4 (f_inf : RealGL4 → ℂ) : Prop :=
  IsAdmissibleEllipticTest4 f_inf ∧
    ∃ φ₀ : ℝ × ℝ × ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧
      HasCompactSupport φ₀ ∧
      tsupport φ₀ ⊆ regularEllipticParamDomain4 ∧
      (∀ u θ₁ θ₂ : ℝ, φ₀ (-u, θ₂, θ₁) = φ₀ (u, θ₁, θ₂)) ∧
      ∀ (u : ℝ), ∀ θ₁ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ θ₂ ∈ Set.Ioo (0 : ℝ) Real.pi,
        archNormalizedT02Orbital4 f_inf u θ₁ θ₂ =
          radialHarishChandraSpeh4 (fun u' t₁' t₂' => φ₀ (u', t₁', t₂')) u θ₁ θ₂

/-- Harish-Chandra Weyl character trace integral
$\operatorname{Tr}\Pi_\infty(f_\infty) = \int_{\mathbb{R}} \int_0^\pi \int_0^\pi
\phi_{f_\infty}(u, \theta_1, \theta_2)\, \mathcal{N}_{\Pi_\infty}(u, \theta_1, \theta_2)\,
d\theta_2\, d\theta_1\, du$ for $f_\infty$ supported on $\Omega_{0, 2}$. -/
def archEllipticWeylTrace4 (f_inf : RealGL4 → ℂ) (N_char : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ u : ℝ,
    ∫ θ₁ in Set.Ioo (0 : ℝ) Real.pi,
      ∫ θ₂ in Set.Ioo (0 : ℝ) Real.pi,
        archNormalizedT02Orbital4 f_inf u θ₁ θ₂ * N_char u θ₁ θ₂

/-- Exact complex-exponential Weyl-normalized character numerator
$|\Delta_{\mathrm{GL}_4}|^{1/2} \Theta_{\operatorname{Speh}(\pi_{s_1, s_2}, 2)}$ on
$T_{0, 2}^{\mathrm{reg}}(\mathbb{R})$ for arbitrary complex inducing exponents $s_1, s_2 \in \mathbb{C}$
(covering all unitary spherical/non-spherical Maass Speh representations $s_j = i\tau_j$,
complementary-series Speh representations, and degenerate $P_{2, 2}$ Eisenstein characters). -/
def maassSpehWeylNumerator4 (s₁ s₂ : ℂ) (u θ₁ θ₂ : ℝ) : ℂ :=
  (4 : ℂ) *
    (Complex.exp (2 * (s₁ - s₂) * (u : ℂ)) + Complex.exp (-2 * (s₁ - s₂) * (u : ℂ))) *
    ((Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ)

/-- Exact Badulescu–Renard (*Compos. Math.* **146** (2010), §14.2 eq. (14.4)) Weyl-normalized
character numerator $|\Delta_{\mathrm{GL}_4}|^{1/2} \Theta_{\operatorname{Speh}(D_\kappa, 2)}$ of
the holomorphic residual Speh representation $\operatorname{Speh}(D_\kappa, 2)$ across all
$\kappa \ge 2$ (including non-regular coherent continuation at $\kappa = 2$). -/
def holoSpehWeylNumerator4 (κ : ℕ) (u θ₁ θ₂ : ℝ) : ℂ :=
  (((8 * Real.cosh (2 * u) * Real.sin (((κ : ℝ) - 1) * θ₁) * Real.sin (((κ : ℝ) - 1) * θ₂) -
    4 * (Real.sin ((κ : ℝ) * θ₁) * Real.sin (((κ : ℝ) - 2) * θ₂) +
      Real.sin (((κ : ℝ) - 2) * θ₁) * Real.sin ((κ : ℝ) * θ₂)) : ℝ) : ℂ))

/-- Exact complex-twist Weyl-normalized character numerator of
$\operatorname{Ind}_{P_{2, 2}(\mathbb{R})}^{\mathrm{GL}_4(\mathbb{R})}\bigl(D_{k_1}|\det|^{i t}
\boxtimes D_{k_2}|\det|^{-i t}\bigr)$ on $T_{0, 2}^{\mathrm{reg}}(\mathbb{R})$, specializing at
$t = 0$ to $\mathrm{Sym}^3(D_\kappa)$ for $(k_1, k_2) = (3\kappa - 2, \kappa)$ and to
$D_{\kappa_1} \boxtimes D_{\kappa_2}$ for $(k_1, k_2) = (\kappa_1 + \kappa_2 - 1, \kappa_1 - \kappa_2 + 1)$
($\kappa_1 > \kappa_2 \ge 2$). -/
def inducedDiscreteSeriesWeylNumerator4 (k₁ k₂ : ℕ) (t : ℝ) (u θ₁ θ₂ : ℝ) : ℂ :=
  (4 : ℂ) *
    (Complex.exp (4 * Complex.I * (t : ℂ) * (u : ℂ)) *
      ((Real.sin (((k₁ : ℝ) - 1) * θ₁) * Real.sin (((k₂ : ℝ) - 1) * θ₂) : ℝ) : ℂ) +
    Complex.exp (-4 * Complex.I * (t : ℂ) * (u : ℂ)) *
      ((Real.sin (((k₂ : ℝ) - 1) * θ₁) * Real.sin (((k₁ : ℝ) - 1) * θ₂) : ℝ) : ℂ))

/-- Exterior-square palindromic Arthur diagonal ray kernel
$K_-(u, \theta_1, \theta_2) = |\Delta_{\mathrm{GL}_4}(u, \theta_1, \theta_2)|^{1/2} / (y_0 - y_2)^2$. -/
def arthurRayKernelMinus4 (u θ₁ θ₂ : ℝ) : ℂ :=
  let y₀ := 2 * (Real.exp u * Real.cos θ₁ + Real.exp (-u) * Real.cos θ₂)
  let y₂ := 2 * (Real.exp (-u) * Real.cos θ₁ + Real.exp u * Real.cos θ₂)
  (((weylDenominatorT02 u θ₁ θ₂ / ((y₀ - y₂) ^ 2) : ℝ) : ℂ))

/-- Exterior-square anti-palindromic Arthur diagonal ray kernel
$K_+(u, \theta_1, \theta_2) = |\Delta_{\mathrm{GL}_4}(u, \theta_1, \theta_2)|^{1/2} / (y_0 + y_2)^2$. -/
def arthurRayKernelPlus4 (u θ₁ θ₂ : ℝ) : ℂ :=
  let y₀ := 2 * (Real.exp u * Real.cos θ₁ + Real.exp (-u) * Real.cos θ₂)
  let y₂ := 2 * (Real.exp (-u) * Real.cos θ₁ + Real.exp u * Real.cos θ₂)
  (((weylDenominatorT02 u θ₁ θ₂ / ((y₀ + y₂) ^ 2) : ℝ) : ℂ))

/-! ### 3. Reuse of `HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 4` & Hybrid Tschirnhaus–Kuznetsov Transforms -/

/-- Direct specialization of `HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 4` to rational
integer quartic parameters $b \in \mathbb{Z}^3$, determinant $c \in \mathbb{Z}$, and principal
modulus ideal $(M) \triangleleft \mathcal{O}_{\mathbb{Q}}$ (zero duplicate ideal-counting definitions). -/
def quarticOrbitalZetaCoeff (b : Fin 3 → ℤ) (c : ℤ) (M : ℕ) : ℤ :=
  globalReducedIdealCoeff ℚ 4 (fun i => (b i : 𝓞 ℚ)) (c : 𝓞 ℚ) (Ideal.span {(M : 𝓞 ℚ)})

/-- Anisotropically rescaled quartic Steinberg–Hitchin coordinates
$(b_0 C^{-1/4},\; b_1 C^{-2/4},\; b_2 C^{-3/4})$ at positive determinant $C > 0$. -/
def rescaledQuarticCoord (C_det : ℝ) (b : Fin 3 → ℤ) : Fin 3 → ℝ :=
  ![(b 0 : ℝ) / Real.rpow C_det ((1 : ℝ) / 4),
    (b 1 : ℝ) / Real.rpow C_det ((2 : ℝ) / 4),
    (b 2 : ℝ) / Real.rpow C_det ((3 : ℝ) / 4)]

/-- Standard additive character $e_M(z) = \exp(2\pi i z / M)$ modulo $M$. -/
def addCharMod (M : ℕ) (z : ℤ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) / (M : ℂ))

/-- Canonical integer lift `Fin 3 → ℤ` of `β : Fin 3 → ZMod M`. -/
def zmodLiftVec4 (M : ℕ) (β : Fin 3 → ZMod M) : Fin 3 → ℤ :=
  fun i => ((β i).val : ℤ)

/-- Finite-ring Fourier transform $\widehat{C}_{4, M}(\xi; c) =
\sum_{\beta \in (\mathbb{Z}/M\mathbb{Z})^3} C_4(\beta, c; M)\, e_M(-\beta \cdot \xi)$. -/
def quarticMonogenicFourier4 (M : ℕ) [NeZero M] (c : ℤ) (ξ : Fin 3 → ℤ) : ℂ :=
  ∑ β : Fin 3 → ZMod M,
    (quarticOrbitalZetaCoeff (zmodLiftVec4 M β) c M : ℂ) *
      addCharMod M (-(∑ i : Fin 3, ((β i).val : ℤ) * ξ i))

/-- Anisotropically rescaled 3D archimedean Fourier transform
$\widehat{\Psi}\bigl(C^{1/4}\xi_0 / M,\; C^{2/4}\xi_1 / M,\; C^{3/4}\xi_2 / M\bigr)$ with
$e(-y \cdot \nu)$ sign convention (paired with `quarticMonogenicFourier4 M c (-ξ)`). -/
def rescaledArchFourier4 (Ψ : (Fin 3 → ℝ) → ℂ) (C_det : ℝ) (M : ℕ) (ξ : Fin 3 → ℤ) : ℂ :=
  ∫ y : Fin 3 → ℝ,
    Ψ y *
      Complex.exp
        (-(2 * (Real.pi : ℂ) * Complex.I *
          (((((Real.rpow C_det ((1 : ℝ) / 4) * (ξ 0 : ℝ) / (M : ℝ)) * y 0) +
             ((Real.rpow C_det ((2 : ℝ) / 4) * (ξ 1 : ℝ) / (M : ℝ)) * y 1) +
             ((Real.rpow C_det ((3 : ℝ) / 4) * (ξ 2 : ℝ) / (M : ℝ)) * y 2)) : ℝ) : ℂ)))

/-- Partial $(y_1, y_2)$-Fourier/marginal transform
$\Phi_\Psi(y_0; \nu_1) = \int_{\mathbb{R}} \bigl(\int_{\mathbb{R}} \Psi(y_0, y_1, y_2)\, dy_2\bigr)
e(-y_1 \nu_1)\, dy_1$ governing the 1D Fresnel–Kuznetsov dual fiber (compactly supported in $y_0$
when $\Psi$ is compactly supported). -/
def partialSteinbergFourier1 (Ψ : (Fin 3 → ℝ) → ℂ) (y₀ ν₁ : ℝ) : ℂ :=
  ∫ y₁ : ℝ,
    (∫ y₂ : ℝ, Ψ ![y₀, y₁, y₂]) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((y₁ * ν₁ : ℝ) : ℂ)))

/-- Classical $\mathrm{GL}_2$ Kloosterman sum
$S(m, n; d) = \sum_{u \in (\mathbb{Z}/d\mathbb{Z})^\times} e_d(u m + u^{-1} n)$. -/
def kloostermanSum (d : ℕ) [NeZero d] (m n : ℤ) : ℂ :=
  ∑ u : (ZMod d)ˣ,
    addCharMod d
      ((((u : ZMod d).val : ℤ) * m) + (((((u⁻¹ : (ZMod d)ˣ) : ZMod d).val : ℤ) * n)))

/-- Complete 1D quadratic Gauss sum
$G(a, k; d) = \sum_{u \in \mathbb{Z}/d\mathbb{Z}} e_d(a u^2 + k u)$ modulo $d$. -/
def quadraticGaussSum (d : ℕ) [NeZero d] (a k : ℤ) : ℂ :=
  ∑ u : ZMod d,
    addCharMod d ((a * (((u.val : ℤ)) ^ 2)) + (k * (u.val : ℤ)))

/-- Canonical modular inverse representative of $x \in \mathbb{Z}$ modulo $d$ in $\{0, \dots, d - 1\}$. -/
def modInvRep (d : ℕ) (x : ℤ) : ℤ :=
  (((x : ZMod d)⁻¹).val : ℤ)

/-! ### 4. Unified Main Theorem -/

namespace Claim

/-- **Group-Level Harish-Chandra Speh Residual Elimination and All-Modulus Tschirnhaus–Kuznetsov
Beyond Endoscopy Dual Resummation on $\mathrm{GL}_4(\mathbb{Q})$**:
1. **Non-Vacuity, Positive Functorial Lift Realization on `RealGL4` & Exact Harish-Chandra Eigenvalues**:
   - On cohomological $T_{0, 2}(\mathbb{R})$ characters, `radialHarishChandraSpeh4` multiplies
     $\mathrm{Sym}^3(D_\kappa)$ (`(3κ - 2, κ)`) by $\kappa(\kappa - 2)(2\kappa - 3)(2\kappa - 1)$
     and $D_{\kappa_1} \boxtimes D_{\kappa_2}$ (`(κ₁ + κ₂ - 1, κ₁ - κ₂ + 1)`, $\kappa_1 > \kappa_2$)
     by $\kappa_1(\kappa_1 - 2)\kappa_2(\kappa_2 - 2)$;
   - For every $\kappa \ge 3$, there exists a genuine smooth (`ContDiffOn ℝ (⊤ : ℕ∞)`) group-level
     test function `f_inf : RealGL4 → ℂ` satisfying `IsSpehEliminatedEllipticTest4 f_inf` with
     $\operatorname{Re}\operatorname{Tr}\mathrm{Sym}^3(D_\kappa)(f_\infty) > 0$; and for every
     $\kappa_1 > \kappa_2 \ge 3$ (including near-diagonal weights $\kappa_1 - \kappa_2 \in \{1, 2\}$),
     there exists `f_inf : RealGL4 → ℂ` satisfying `IsSpehEliminatedEllipticTest4 f_inf` with
     $\operatorname{Re}\operatorname{Tr}(D_{\kappa_1} \boxtimes D_{\kappa_2})(f_\infty) > 0$.
2. **Universal Group-Level Residual Speh, Trivial & Exterior-Square Ray Annihilation + Weyl Bridge**:
   For every `f_inf : RealGL4 → ℂ` satisfying `IsSpehEliminatedEllipticTest4 f_inf`:
   - `archTrivialTrace4 f_inf = ∫ y : Fin 3 → ℝ, archNormalizedSteinberg4 f_inf y` and
     `archTrivialTrace4 f_inf = 0`;
   - `archEllipticWeylTrace4 f_inf (maassSpehWeylNumerator4 s₁ s₂) = 0` for all $s_1, s_2 \in \mathbb{C}$
     (eliminating all spherical/non-spherical Maass Speh and degenerate $P_{2, 2}$ Eisenstein characters);
   - `archEllipticWeylTrace4 f_inf (holoSpehWeylNumerator4 κ) = 0` for all $\kappa \ge 2$
     (eliminating all Badulescu–Renard holomorphic residual Speh representations); and
   - `radialHarishChandraSpeh4 arthurRayKernelMinus4` and `radialHarishChandraSpeh4 arthurRayKernelPlus4`
     vanish identically on $\{(u, \theta_1, \theta_2) \in \mathbb{R} \times (0, \pi)^2 :
     u \neq 0 \wedge \cos\theta_1 \neq \cos\theta_2 \wedge \cos\theta_1 \neq -\cos\theta_2\}$.
3. **Zero-Completion $\mathbb{Q}$-Irreducibility, Zero-Mode-Free 3D Coset Poisson Identity &
   All-Modulus Hybrid Tschirnhaus–Fresnel–Kuznetsov Resummation on the Same Group Test Function**:
   For every `f_inf : RealGL4 → ℂ` satisfying `IsSpehEliminatedEllipticTest4 f_inf`, setting
   `Ψ := archNormalizedSteinberg4 f_inf`:
   - `ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ totallyComplexQuarticChamber4`,
     and there exists `P₀ : ℕ` such that for every prime `p ≥ P₀` and every `b : Fin 3 → ℤ` with
     `rescaledQuarticCoord (p : ℝ) b ∈ tsupport Ψ`, `steinbergCharPoly 4 b (p : ℤ)` is irreducible
     over `ℚ` with `0 < quarticDiscReal (fun i => (b i : ℝ)) (p : ℝ)`;
   - For every positive determinant `c : ℕ+` and every modulus `M : ℕ+`, both the lattice sum and
     the strictly nonzero dual Poisson sum (`ξ ≠ 0`, with the zero mode `ξ = 0` eliminated by
     `archTrivialTrace4 f_inf = 0`) converge absolutely (`Summable`) and satisfy
     `∑' b, quarticOrbitalZetaCoeff b c M * Ψ (rescaledQuarticCoord c b) = (c^{3/2} / M^3) ∑' ξ : {ξ // ξ ≠ 0}, quarticMonogenicFourier4 M c (-ξ.1) * rescaledArchFourier4 Ψ c M ξ.1`;
   - On the dominant Tschirnhaus parabolic hyperplane `ξ 2 = 0`, `quarticMonogenicFourier4 M c ![ξ₀, ξ₁, 0]`
     vanishes unless `q ^ ((r + 1) / 2) ∣ ξ₀, ξ₁` for every prime power `q ^ r ∣ M` (and vanishes on
     `ξ₁ = 0` whenever `(M : ℤ) ∤ ξ₀`), factors across **all** coprime hybrid moduli `M = M₀ * d ^ 2`
     (`Nat.Coprime M₀ d`, `1 ≤ M₀`, `1 ≤ d`, including even $d$ and prime powers) and **all**
     `c ∈ ℤ` (including $\gcd(c, d) > 1$) for all `η₀ η₁ : ℤ` with `Nat.Coprime η₁.natAbs d` as
     `quarticMonogenicFourier4 (M₀ * d ^ 2) c ![-(M₀ * d : ℤ) * η₀, -(M₀ * d : ℤ) * η₁, 0] = quarticMonogenicFourier4 M₀ c 0 * d ^ 4 * addCharMod d (-modInvRep d η₁ * η₀ ^ 2) * kloostermanSum d η₁ (c * η₁)`,
     and for every prime `p`, every coprime hybrid modulus `M = M₀ * d ^ 2` (`Nat.Coprime M₀ d`,
     `1 ≤ M₀`, `1 ≤ d`), and every nonzero `η₁ : ℤ` with `Nat.Coprime η₁.natAbs d`, the inner
     3D-Poisson dual fiber over `η₀ : ℤ` converges absolutely and resums identically into the
     finite-support $\mathrm{GL}_2$ Kuznetsov–Kloosterman Gauss sum:
     `(p^{3/2} / (M₀ * d ^ 2)^3) * ∑' η₀ : ℤ, quarticMonogenicFourier4 (M₀ * d ^ 2) p ![-(M₀ * d) * η₀, -(M₀ * d) * η₁, 0] * rescaledArchFourier4 Ψ p (M₀ * d ^ 2) ![(M₀ * d) * η₀, (M₀ * d) * η₁, 0] = p^{5/4} * (quarticMonogenicFourier4 M₀ p 0 / M₀^3) * (kloostermanSum d η₁ (p * η₁) / d^2) * ∑' k : ℤ, quadraticGaussSum d (-modInvRep d η₁) k * partialSteinbergFourier1 Ψ (k / p^{1/4}) (p^{1/2} * η₁ / d)`. -/
def gl4_speh_eliminated_tschirnhaus_kuznetsov_isolation : Prop :=
  -- (1) Exact Harish-Chandra eigenvalues & non-vacuity existence of genuine group-level witnesses on RealGL4
  ((∀ (κ : ℕ) (u θ₁ θ₂ : ℝ), 3 ≤ κ →
      radialHarishChandraSpeh4 (inducedDiscreteSeriesWeylNumerator4 (3 * κ - 2) κ 0) u θ₁ θ₂ =
        ((((κ : ℝ) * ((κ : ℝ) - 2) * (2 * (κ : ℝ) - 3) * (2 * (κ : ℝ) - 1) : ℝ) : ℂ)) *
          inducedDiscreteSeriesWeylNumerator4 (3 * κ - 2) κ 0 u θ₁ θ₂) ∧
    (∀ (κ₁ κ₂ : ℕ) (u θ₁ θ₂ : ℝ), 3 ≤ κ₂ → κ₂ < κ₁ →
      radialHarishChandraSpeh4
          (inducedDiscreteSeriesWeylNumerator4 (κ₁ + κ₂ - 1) (κ₁ - κ₂ + 1) 0) u θ₁ θ₂ =
        ((((κ₁ : ℝ) * ((κ₁ : ℝ) - 2) * (κ₂ : ℝ) * ((κ₂ : ℝ) - 2) : ℝ) : ℂ)) *
          inducedDiscreteSeriesWeylNumerator4 (κ₁ + κ₂ - 1) (κ₁ - κ₂ + 1) 0 u θ₁ θ₂) ∧
    (∀ κ : ℕ, 3 ≤ κ →
      ∃ f_inf : RealGL4 → ℂ,
        IsSpehEliminatedEllipticTest4 f_inf ∧
        0 < (archEllipticWeylTrace4 f_inf
          (inducedDiscreteSeriesWeylNumerator4 (3 * κ - 2) κ 0)).re) ∧
    (∀ κ₁ κ₂ : ℕ, 3 ≤ κ₂ → κ₂ < κ₁ →
      ∃ f_inf : RealGL4 → ℂ,
        IsSpehEliminatedEllipticTest4 f_inf ∧
        0 < (archEllipticWeylTrace4 f_inf
          (inducedDiscreteSeriesWeylNumerator4 (κ₁ + κ₂ - 1) (κ₁ - κ₂ + 1) 0)).re)) ∧
  -- (2) Universal group-level residual Speh, trivial & Arthur diagonal ray annihilation + Weyl bridge
  ((∀ (u θ₁ θ₂ : ℝ),
      θ₁ ∈ Set.Ioo (0 : ℝ) Real.pi → θ₂ ∈ Set.Ioo (0 : ℝ) Real.pi →
      u ≠ 0 → Real.cos θ₁ ≠ Real.cos θ₂ → Real.cos θ₁ ≠ -Real.cos θ₂ →
        radialHarishChandraSpeh4 arthurRayKernelMinus4 u θ₁ θ₂ = 0 ∧
          radialHarishChandraSpeh4 arthurRayKernelPlus4 u θ₁ θ₂ = 0) ∧
    (∀ f_inf : RealGL4 → ℂ, IsSpehEliminatedEllipticTest4 f_inf →
      archTrivialTrace4 f_inf = (∫ y : Fin 3 → ℝ, archNormalizedSteinberg4 f_inf y) ∧
      archTrivialTrace4 f_inf = 0 ∧
      (∀ s₁ s₂ : ℂ, archEllipticWeylTrace4 f_inf (maassSpehWeylNumerator4 s₁ s₂) = 0) ∧
      (∀ κ : ℕ, 2 ≤ κ → archEllipticWeylTrace4 f_inf (holoSpehWeylNumerator4 κ) = 0))) ∧
  -- (3) Zero-completion Q-irreducibility, zero-mode-free 3D coset Poisson identity &
  --     all-modulus hybrid Tschirnhaus-Fresnel-Kuznetsov resummation on Ψ = archNormalizedSteinberg4 f_inf
  (∀ f_inf : RealGL4 → ℂ, IsSpehEliminatedEllipticTest4 f_inf →
    let Ψ : (Fin 3 → ℝ) → ℂ := archNormalizedSteinberg4 f_inf
    ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
    HasCompactSupport Ψ ∧
    tsupport Ψ ⊆ totallyComplexQuarticChamber4 ∧
    (∃ P₀ : ℕ, ∀ (p : ℕ), p.Prime → P₀ ≤ p → ∀ b : Fin 3 → ℤ,
      rescaledQuarticCoord (p : ℝ) b ∈ tsupport Ψ →
        0 < quarticDiscReal (fun i => (b i : ℝ)) (p : ℝ) ∧
          Irreducible (Polynomial.map (Int.castRingHom ℚ) (steinbergCharPoly 4 b (p : ℤ)))) ∧
    (∀ (c M : ℕ+),
      haveI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
      Summable (fun b : Fin 3 → ℤ =>
        (quarticOrbitalZetaCoeff b ((c : ℕ) : ℤ) (M : ℕ) : ℂ) *
          Ψ (rescaledQuarticCoord ((c : ℕ) : ℝ) b)) ∧
      Summable (fun ξ : {ξ : Fin 3 → ℤ // ξ ≠ 0} =>
        quarticMonogenicFourier4 (M : ℕ) ((c : ℕ) : ℤ) (-ξ.1) *
          rescaledArchFourier4 Ψ ((c : ℕ) : ℝ) (M : ℕ) ξ.1) ∧
      (∑' b : Fin 3 → ℤ,
          (quarticOrbitalZetaCoeff b ((c : ℕ) : ℤ) (M : ℕ) : ℂ) *
            Ψ (rescaledQuarticCoord ((c : ℕ) : ℝ) b)) =
        (((Real.rpow ((c : ℕ) : ℝ) ((3 : ℝ) / 2) : ℝ) : ℂ) / (((M : ℕ) : ℂ) ^ 3)) *
          ∑' ξ : {ξ : Fin 3 → ℤ // ξ ≠ 0},
            quarticMonogenicFourier4 (M : ℕ) ((c : ℕ) : ℤ) (-ξ.1) *
              rescaledArchFourier4 Ψ ((c : ℕ) : ℝ) (M : ℕ) ξ.1) ∧
    (∀ (M : ℕ) [NeZero M] (c ξ₀ ξ₁ : ℤ),
      ((∃ (q r : ℕ), q.Prime ∧ 1 ≤ r ∧ q ^ r ∣ M ∧
          (¬ (((q : ℤ) ^ ((r + 1) / 2)) ∣ ξ₀) ∨ ¬ (((q : ℤ) ^ ((r + 1) / 2)) ∣ ξ₁))) →
        quarticMonogenicFourier4 M c ![ξ₀, ξ₁, 0] = 0) ∧
      (¬ ((M : ℤ) ∣ ξ₀) → quarticMonogenicFourier4 M c ![ξ₀, 0, 0] = 0)) ∧
    (∀ (M₀ d : ℕ) (hM₀ : 1 ≤ M₀) (hd : 1 ≤ d),
      Nat.Coprime M₀ d →
      haveI : NeZero M₀ := ⟨Nat.ne_of_gt hM₀⟩
      haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
      haveI : NeZero (M₀ * d ^ 2) := ⟨Nat.ne_of_gt (Nat.mul_pos hM₀ (pow_pos hd 2))⟩
      (∀ (c η₀ η₁ : ℤ), Nat.Coprime η₁.natAbs d →
        quarticMonogenicFourier4 (M₀ * d ^ 2) c
            ![-((M₀ * d : ℕ) : ℤ) * η₀, -((M₀ * d : ℕ) : ℤ) * η₁, 0] =
          quarticMonogenicFourier4 M₀ c 0 *
            ((d : ℂ) ^ 4) *
            addCharMod d (-(modInvRep d η₁ * (η₀ ^ 2))) *
            kloostermanSum d η₁ (c * η₁)) ∧
      (∀ (p : ℕ), p.Prime → ∀ η₁ : ℤ, η₁ ≠ 0 → Nat.Coprime η₁.natAbs d →
        Summable (fun η₀ : ℤ =>
          quarticMonogenicFourier4 (M₀ * d ^ 2) (p : ℤ)
              ![-((M₀ * d : ℕ) : ℤ) * η₀, -((M₀ * d : ℕ) : ℤ) * η₁, 0] *
            rescaledArchFourier4 Ψ (p : ℝ) (M₀ * d ^ 2)
              ![((M₀ * d : ℕ) : ℤ) * η₀, ((M₀ * d : ℕ) : ℤ) * η₁, 0]) ∧
        Summable (fun k : ℤ =>
          quadraticGaussSum d (-modInvRep d η₁) k *
            partialSteinbergFourier1 Ψ
              ((k : ℝ) / Real.rpow (p : ℝ) ((1 : ℝ) / 4))
              ((Real.rpow (p : ℝ) ((1 : ℝ) / 2) * (η₁ : ℝ)) / (d : ℝ))) ∧
        ((((Real.rpow (p : ℝ) ((3 : ℝ) / 2) : ℝ) : ℂ) /
              (((M₀ * d ^ 2 : ℕ) : ℂ) ^ 3)) *
            ∑' η₀ : ℤ,
              quarticMonogenicFourier4 (M₀ * d ^ 2) (p : ℤ)
                  ![-((M₀ * d : ℕ) : ℤ) * η₀, -((M₀ * d : ℕ) : ℤ) * η₁, 0] *
                rescaledArchFourier4 Ψ (p : ℝ) (M₀ * d ^ 2)
                  ![((M₀ * d : ℕ) : ℤ) * η₀, ((M₀ * d : ℕ) : ℤ) * η₁, 0]) =
          (((Real.rpow (p : ℝ) ((5 : ℝ) / 4) : ℝ) : ℂ)) *
            (quarticMonogenicFourier4 M₀ (p : ℤ) 0 / ((M₀ : ℂ) ^ 3)) *
            (kloostermanSum d η₁ ((p : ℤ) * η₁) / ((d : ℂ) ^ 2)) *
            ∑' k : ℤ,
              quadraticGaussSum d (-modInvRep d η₁) k *
                partialSteinbergFourier1 Ψ
                  ((k : ℝ) / Real.rpow (p : ℝ) ((1 : ℝ) / 4))
                  ((Real.rpow (p : ℝ) ((1 : ℝ) / 2) * (η₁ : ℝ)) / (d : ℝ)))))

end Claim

end

end TruthMines.Results.GL4TschirnhausSpehIsolation
