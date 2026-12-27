module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetricAndSlowRotation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Einstein-to-Frame-Defect Reduction, Complex Weyl Bochner Identity, and Automatic Two-Horizon Boundary-Flux Vanishing

Closes the full geometric bridge from concrete smooth two-horizon stationary axisymmetric
Einstein–de Sitter exteriors `(U, V, a, Y, lam)` (`SmoothTwoHorizonConformalEinstein`) on
`D = [0, π]²` to the `E = 0`-free Coulomb-gauge frame-defect Dirichlet system `(I)–(II)` and
Four-Current `(J₁, J₂)` Petrov Type-D uniqueness theorems:

1. **Direct Einstein + Virasoro + Coulomb Derivation of `(B1)–(B5)`, `(L1)–(L4)`, `(I)–(II)`,
   and the Universal Complex Weyl Bochner PDE**:
   From `(conformalEqV, conformalEqU, conformalEqY, conformalEqA, virasoroSym, virasoroIm,
   coulombGaugeEq) = 0` alone, proves for the concrete definitions
   `coulombFrameDefectT1`, `coulombFrameDefectT2`, `coulombWeylNp`, `coulombWeylNm`,
   `coulombTypeDDefectMp`, `coulombTypeDDefectMm`, and `wirtingerSelfDualWeyl`:
   - `(B1)` complex Weyl Bianchi gradient laws `∂_μ E = (3/2)(N₊ C - L E)` and
     `∂̄_μ E = (3/2)(N₋ A - L̄ E)`;
   - `(B2)` chiral Weyl divergence laws for `∂̄_μ N₊` and `∂_μ N₋` by commuting `[∂̄_μ, ∂_μ]`
     on `A` and `C`;
   - `(L1)–(L4)` and the `E = 0`-free second-order linear elliptic system `(I)–(II)`;
   - **Universal Complex Weyl Bochner PDE**:
     `4 ∂_μ ∂̄_μ E + 6 (L̄ ∂_μ E + L ∂̄_μ E) = e^{2a} (4 Λ E - 3 E² - 9 N₊ N₋)` and its
     exact `ρ³`-weighted divergence form `div_μ(ρ³ ∇E) = ρ³ e^{2a} (4 Λ E - 3 E² - 9 N₊ N₋)`.
2. **Automatic Horizon Zeroth Law, Constant Axis Conical Ratio, `O(sin x sin y)` Edge/Corner
   Decay of `(T₁, T₂)`, `E ≠ 0` Existence, and `O(sin δ) → 0` Boundary-Flux Vanishing**:
   On every `SmoothTwoHorizonConformalEinstein`, derives:
   - the Horizon Zeroth Law `(a_y - (u₀)_y / u₀)|_{x ∈ {0, π}} = 0` and constant polar-axis
     conical ratio `(a_x - (v₀)_x / v₀)|_{y ∈ {0, π}} = 0` directly from `virasoroIm = 0`;
   - uniform `O(sin x sin y)` decay of `‖T₁‖, ‖T₂‖` and uniform boundedness of
     `‖∂_μ T₁‖, ‖∂̄_μ T₂‖` across all edges and corners of `(0, π)²`;
   - automatic vanishing `Tendsto shrunkRectBoundaryFlux (𝓝[>] 0) (𝓝 0)` for both
     `frameDefectFluxOmega` (`Ω = 0`) and `fourCurrentCombinedVec`;
   - automatic interior non-vanishing `∃ p₀ ∈ (0, π)², E p₀ ≠ 0` from Gauss–Bonnet (`Λ > 0`);
   - concrete end-to-end Petrov Type-D uniqueness theorems on `SmoothTwoHorizonConformalEinstein`
     for slow rotation `|J| ≤ J₀(Λ, A_b, A_c)`, `Re E ≥ 0` / negative-`Re E` barrier, and
     the all-spin Four-Current `(lam₁, lam₂, μ_c, ν_c)` cone, plus constructive Boyer–Lindquist
     Kerr–de Sitter spin subextremality `|a| < r_+` and nonsingular Coulomb boost `P² - Q² > 0`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Pure Complex-Ring Algebraic Identities for `(B1)`, `(B2)`, and Complex Weyl Bochner -/

private theorem coulombShear_conj_cross_eq
    (μ : ℝ) (U V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) :
    coulombShearA μ U V Y lam p * starRingEnd ℂ (coulombShearC μ U V Y lam p) =
      (wirtingerRatioGrad μ U V p) ^ 2 + (wirtingerTwist μ V Y p) ^ 2 ∧
    starRingEnd ℂ (coulombShearA μ U V Y lam p) * coulombShearC μ U V Y lam p =
      (starRingEnd ℂ (wirtingerRatioGrad μ U V p)) ^ 2 +
        (starRingEnd ℂ (wirtingerTwist μ V Y p)) ^ 2 := by
  unfold coulombShearA coulombShearC
  have hexp : Real.exp (-lam p) * Real.exp (lam p) = 1 := by
    rw [← Real.exp_add]; simp
  have hexpC : (Real.exp (-lam p) : ℂ) * (Real.exp (lam p) : ℂ) = 1 := by
    exact_mod_cast hexp
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
  set s := wirtingerRatioGrad μ U V p
  set j := wirtingerTwist μ V Y p
  set sb := starRingEnd ℂ s
  set jb := starRingEnd ℂ j
  refine ⟨?_, ?_⟩
  · calc
      ((Real.exp (-lam p) : ℂ) * (s + Complex.I * j)) *
          ((Real.exp (lam p) : ℂ) * (s + -Complex.I * j))
          = ((Real.exp (-lam p) : ℂ) * (Real.exp (lam p) : ℂ)) *
              ((s + Complex.I * j) * (s - Complex.I * j)) := by ring
      _ = s ^ 2 + j ^ 2 := by
          rw [hexpC, one_mul]
          linear_combination -(j ^ 2) * Complex.I_mul_I
  · calc
      ((Real.exp (-lam p) : ℂ) * (sb + -Complex.I * jb)) *
          ((Real.exp (lam p) : ℂ) * (sb + Complex.I * jb))
          = ((Real.exp (-lam p) : ℂ) * (Real.exp (lam p) : ℂ)) *
              ((sb - Complex.I * jb) * (sb + Complex.I * jb)) := by ring
      _ = sb ^ 2 + jb ^ 2 := by
          rw [hexpC, one_mul]
          linear_combination -(jb ^ 2) * Complex.I_mul_I

private theorem coulombWeylNp_unfold_dzA
    (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) :
    dzConformal μ (coulombShearA μ U V Y lam) p =
      (2 * dzConformal μ (fun q => (a q : ℂ)) p -
          coulombBoostDrift μ V Y lam p -
          wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p -
        (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * coulombWeylNp μ U V a Y lam p := by
  unfold coulombWeylNp
  have hexp : Real.exp (2 * a p) * Real.exp (-(2 * a p)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexpC : (Real.exp (2 * a p) : ℂ) * (Real.exp (-(2 * a p)) : ℂ) = 1 := by
    exact_mod_cast hexp
  linear_combination
    -(dzConformal μ (coulombShearA μ U V Y lam) p -
      (2 * dzConformal μ (fun q => (a q : ℂ)) p -
        coulombBoostDrift μ V Y lam p -
        wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p) * hexpC

private theorem coulombWeylNm_unfold_dbarC
    (μ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) :
    dbarConformal μ (coulombShearC μ U V Y lam) p =
      (2 * dbarConformal μ (fun q => (a q : ℂ)) p +
          starRingEnd ℂ (coulombBoostDrift μ V Y lam p) -
          starRingEnd ℂ (wirtingerAreaGrad μ U V p)) * coulombShearC μ U V Y lam p -
        (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * coulombWeylNm μ U V a Y lam p := by
  unfold coulombWeylNm
  have hexp : Real.exp (2 * a p) * Real.exp (-(2 * a p)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexpC : (Real.exp (2 * a p) : ℂ) * (Real.exp (-(2 * a p)) : ℂ) = 1 := by
    exact_mod_cast hexp
  linear_combination
    -(dbarConformal μ (coulombShearC μ U V Y lam) p -
      (2 * dbarConformal μ (fun q => (a q : ℂ)) p +
        starRingEnd ℂ (coulombBoostDrift μ V Y lam p) -
        starRingEnd ℂ (wirtingerAreaGrad μ U V p)) * coulombShearC μ U V Y lam p) * hexpC

private theorem b1_dz_algebra
    (em2a e2a Lam az L Lb A C Cb beta Np n2 E : ℂ)
    (he : e2a * em2a = 1)
    (hn2 : n2 = L * Lb + (Lam / 3) * e2a)
    (hE : E = em2a * (n2 - A * C)) :
    (-2 * az * em2a) * (n2 - A * C) +
      em2a * (((2 * az - (3 / 2 : ℂ) * L) * n2 - (1 / 2 : ℂ) * (A * Cb) * Lb) -
        (((2 * az - beta - L) * A - (3 / 2 : ℂ) * e2a * Np) * C +
          A * (beta * C - (1 / 2 : ℂ) * (L * C + Lb * Cb)))) =
    (3 / 2 : ℂ) * (Np * C - L * E) := by
  rw [hE, hn2]
  linear_combination (3 / 2 : ℂ) * Np * C * he

private theorem b1_dbar_algebra
    (em2a e2a Lam azb L Lb A Ab C betab Nm n2 E : ℂ)
    (he : e2a * em2a = 1)
    (hn2 : n2 = L * Lb + (Lam / 3) * e2a)
    (hE : E = em2a * (n2 - A * C)) :
    (-2 * azb * em2a) * (n2 - A * C) +
      em2a * (((2 * azb - (3 / 2 : ℂ) * Lb) * n2 - (1 / 2 : ℂ) * (Ab * C) * L) -
        ((-betab * A - (1 / 2 : ℂ) * (Lb * A + L * Ab)) * C +
          A * ((2 * azb + betab - Lb) * C - (3 / 2 : ℂ) * e2a * Nm))) =
    (3 / 2 : ℂ) * (Nm * A - Lb * E) := by
  rw [hE, hn2]
  linear_combination (3 / 2 : ℂ) * Nm * A * he

private theorem b2_commutator_A_algebra
    (e2a Lam az azb L Lb A Ab Cb beta betab Np dbarNp E ReE ImE : ℂ)
    (he2a : e2a ≠ 0)
    (hE_split : ReE + Complex.I * ImE = E)
    (hB5_conj : Ab * Cb = L * Lb + (Lam / 3) * e2a - e2a * (ReE - Complex.I * ImE))
    (hcomm :
      (2 * ((1 / 4 : ℂ) * e2a * (ReE - Lam / 3)) -
          (-(Complex.I / 2) * e2a * ImE) -
          (-(1 / 2 : ℂ) * Lam * e2a - L * Lb)) * A +
        (2 * az - beta - L) * (-betab * A - (1 / 2 : ℂ) * (Lb * A + L * Ab)) -
        (3 / 2 : ℂ) * ((2 * azb * e2a) * Np + e2a * dbarNp) =
      -((Complex.I / 2) * e2a * ImE) * A -
        betab * ((2 * az - beta - L) * A - (3 / 2 : ℂ) * e2a * Np) -
        (1 / 2 : ℂ) *
          ((-(1 / 2 : ℂ) * Lam * e2a - L * Lb) * A +
            Lb * ((2 * az - beta - L) * A - (3 / 2 : ℂ) * e2a * Np) +
            (2 * az * L - (1 / 2 : ℂ) * (L ^ 2 + A * Cb)) * Ab +
            L * (-beta * Ab - (1 / 2 : ℂ) * (L * Ab + Lb * A)))) :
    dbarNp = -(2 * azb + betab) * Np + (1 / 2 : ℂ) * (E * A - Lb * Np) := by
  have hmul : -(3 / 2 : ℂ) * e2a * dbarNp =
      -(3 / 2 : ℂ) * e2a *
        (-(2 * azb + betab) * Np + (1 / 2 : ℂ) * (E * A - Lb * Np)) := by
    linear_combination hcomm - (3 / 4 : ℂ) * e2a * A * hE_split + (1 / 4 : ℂ) * A * hB5_conj
  have hc : -(3 / 2 : ℂ) * e2a ≠ 0 := mul_ne_zero (by norm_num) he2a
  exact mul_left_cancel₀ hc hmul

private theorem b2_commutator_C_algebra
    (e2a Lam az azb L Lb Ab C Cb beta betab Nm dzNm E ReE ImE : ℂ)
    (he2a : e2a ≠ 0)
    (hE_split : ReE + Complex.I * ImE = E)
    (hB5_conj : Ab * Cb = L * Lb + (Lam / 3) * e2a - e2a * (ReE - Complex.I * ImE))
    (hcomm :
      (2 * ((1 / 4 : ℂ) * e2a * (ReE - Lam / 3)) +
          ((Complex.I / 2) * e2a * ImE) -
          (-(1 / 2 : ℂ) * Lam * e2a - L * Lb)) * C +
        (2 * azb + betab - Lb) * (beta * C - (1 / 2 : ℂ) * (L * C + Lb * Cb)) -
        (3 / 2 : ℂ) * ((2 * az * e2a) * Nm + e2a * dzNm) =
      (-(Complex.I / 2) * e2a * ImE) * C +
        beta * ((2 * azb + betab - Lb) * C - (3 / 2 : ℂ) * e2a * Nm) -
        (1 / 2 : ℂ) *
          ((-(1 / 2 : ℂ) * Lam * e2a - L * Lb) * C +
            L * ((2 * azb + betab - Lb) * C - (3 / 2 : ℂ) * e2a * Nm) +
            (2 * azb * Lb - (1 / 2 : ℂ) * (Lb ^ 2 + Ab * C)) * Cb +
            Lb * (betab * Cb - (1 / 2 : ℂ) * (Lb * Cb + L * C)))) :
    dzNm = -(2 * az - beta) * Nm + (1 / 2 : ℂ) * (E * C - L * Nm) := by
  have hmul : -(3 / 2 : ℂ) * e2a * dzNm =
      -(3 / 2 : ℂ) * e2a *
        (-(2 * az - beta) * Nm + (1 / 2 : ℂ) * (E * C - L * Nm)) := by
    linear_combination hcomm - (3 / 4 : ℂ) * e2a * C * hE_split + (1 / 4 : ℂ) * C * hB5_conj
  have hc : -(3 / 2 : ℂ) * e2a ≠ 0 := mul_ne_zero (by norm_num) he2a
  exact mul_left_cancel₀ hc hmul

private theorem bochner_weyl_algebra
    (e2a Lam az L Lb A C beta Np Nm E : ℂ)
    (hB5 : A * C = L * Lb + (Lam / 3) * e2a - e2a * E) :
    4 * ((3 / 2 : ℂ) *
        (((-(2 * az - beta) * Nm + (1 / 2 : ℂ) * (E * C - L * Nm)) * A +
            Nm * ((2 * az - beta - L) * A - (3 / 2 : ℂ) * e2a * Np)) -
          ((-(1 / 2 : ℂ) * Lam * e2a - L * Lb) * E +
            Lb * ((3 / 2 : ℂ) * (Np * C - L * E))))) +
      6 * (Lb * ((3 / 2 : ℂ) * (Np * C - L * E)) +
        L * ((3 / 2 : ℂ) * (Nm * A - Lb * E))) =
    e2a * (4 * Lam * E - 3 * E ^ 2 - 9 * Np * Nm) := by
  linear_combination 3 * E * hB5

/-! ### 2. Real/Imaginary `ContDiffOn` Helpers & Direct Einstein-to-`(B1)–(B5), (L1)–(L4), (I)–(II), Bochner(E)` Theorem -/

/-- Predicate asserting `C^k` regularity on `S` of both real and imaginary parts of `F : OrbitPlane → ℂ`. -/
def ComplexContDiffOn (k : ℕ) (F : OrbitPlane → ℂ) (S : Set OrbitPlane) : Prop :=
  ContDiffOn ℝ (k : WithTop ℕ∞) (fun q => (F q).re) S ∧
  ContDiffOn ℝ (k : WithTop ℕ∞) (fun q => (F q).im) S

theorem ComplexContDiffOn.of_le {m k : ℕ} (hmk : m ≤ k) {F : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) : ComplexContDiffOn m F S :=
  ⟨hF.1.of_le (by exact_mod_cast hmk), hF.2.of_le (by exact_mod_cast hmk)⟩

theorem ComplexContDiffOn.continuousOn {k : ℕ} {F : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) : ContinuousOn F S := by
  have heq : F = fun q => ((F q).re : ℂ) + ((F q).im : ℂ) * Complex.I :=
    funext fun q => (Complex.re_add_im (F q)).symm
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn hF.1.continuousOn).add
    ((Complex.continuous_ofReal.comp_continuousOn hF.2.continuousOn).mul continuousOn_const)

theorem ComplexContDiffOn.complexDiffAt {k : ℕ} (hk : 1 ≤ k)
    {F : OrbitPlane → ℂ} {S : Set OrbitPlane} (hO : IsOpen S)
    (hF : ComplexContDiffOn k F S) {p : OrbitPlane} (hp : p ∈ S) :
    ComplexDiffAt F p := by
  have h1 := hF.of_le hk
  exact ⟨(h1.1.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide),
         (h1.2.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)⟩

theorem ComplexContDiffOn.const (k : ℕ) (c : ℂ) (S : Set OrbitPlane) :
    ComplexContDiffOn k (fun _ => c) S :=
  ⟨contDiffOn_const, contDiffOn_const⟩

theorem ComplexContDiffOn.ofReal {k : ℕ} {f : OrbitPlane → ℝ} {S : Set OrbitPlane}
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f S) :
    ComplexContDiffOn k (fun q => (f q : ℂ)) S :=
  ⟨hf, contDiffOn_const⟩

theorem ComplexContDiffOn.conj {k : ℕ} {F : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) :
    ComplexContDiffOn k (fun q => starRingEnd ℂ (F q)) S :=
  ⟨hF.1, hF.2.neg⟩

theorem ComplexContDiffOn.neg {k : ℕ} {F : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) :
    ComplexContDiffOn k (fun q => -F q) S :=
  ⟨hF.1.neg, hF.2.neg⟩

theorem ComplexContDiffOn.add {k : ℕ} {F G : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) (hG : ComplexContDiffOn k G S) :
    ComplexContDiffOn k (fun q => F q + G q) S :=
  ⟨hF.1.add hG.1, hF.2.add hG.2⟩

theorem ComplexContDiffOn.sub {k : ℕ} {F G : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) (hG : ComplexContDiffOn k G S) :
    ComplexContDiffOn k (fun q => F q - G q) S :=
  ⟨hF.1.sub hG.1, hF.2.sub hG.2⟩

theorem ComplexContDiffOn.mul {k : ℕ} {F G : OrbitPlane → ℂ} {S : Set OrbitPlane}
    (hF : ComplexContDiffOn k F S) (hG : ComplexContDiffOn k G S) :
    ComplexContDiffOn k (fun q => F q * G q) S := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re]; exact (hF.1.mul hG.1).sub (hF.2.mul hG.2)
  · simp only [Complex.mul_im]; exact (hF.1.mul hG.2).add (hF.2.mul hG.1)

theorem ComplexContDiffOn.div_ofReal {k : ℕ} {F : OrbitPlane → ℂ} {g : OrbitPlane → ℝ}
    {S : Set OrbitPlane} (hF : ComplexContDiffOn k F S)
    (hg : ContDiffOn ℝ (k : WithTop ℕ∞) g S) (hne : ∀ q ∈ S, g q ≠ 0) :
    ComplexContDiffOn k (fun q => F q / (g q : ℂ)) S := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.div_ofReal_re]; exact hF.1.div hg hne
  · simp only [Complex.div_ofReal_im]; exact hF.2.div hg hne

theorem ComplexContDiffOn.dz {k : ℕ} (μ : ℝ) {S : Set OrbitPlane} (hO : IsOpen S)
    {F : OrbitPlane → ℂ} (hF : ComplexContDiffOn (k + 1) F S) :
    ComplexContDiffOn k (dzConformal μ F) S := by
  refine ⟨?_, ?_⟩
  · have : (fun q => (dzConformal μ F q).re) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).re) q +
          dyConformal (fun r => (F r).im) q) := funext (dzConformal_re μ F)
    rw [this]
    exact contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_dxConformal hO hF.1)).add
        (contDiffOn_dyConformal hO hF.2))
  · have : (fun q => (dzConformal μ F q).im) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).im) q -
          dyConformal (fun r => (F r).re) q) := funext (dzConformal_im μ F)
    rw [this]
    exact contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_dxConformal hO hF.2)).sub
        (contDiffOn_dyConformal hO hF.1))

theorem ComplexContDiffOn.dbar {k : ℕ} (μ : ℝ) {S : Set OrbitPlane} (hO : IsOpen S)
    {F : OrbitPlane → ℂ} (hF : ComplexContDiffOn (k + 1) F S) :
    ComplexContDiffOn k (dbarConformal μ F) S := by
  refine ⟨?_, ?_⟩
  · have : (fun q => (dbarConformal μ F q).re) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).re) q -
          dyConformal (fun r => (F r).im) q) := funext (dbarConformal_re μ F)
    rw [this]
    exact contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_dxConformal hO hF.1)).sub
        (contDiffOn_dyConformal hO hF.2))
  · have : (fun q => (dbarConformal μ F q).im) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).im) q +
          dyConformal (fun r => (F r).re) q) := funext (dbarConformal_im μ F)
    rw [this]
    exact contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_dxConformal hO hF.2)).add
        (contDiffOn_dyConformal hO hF.1))

theorem dzConformal_congr {μ : ℝ} {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (h : F =ᶠ[𝓝 p] G) : dzConformal μ F p = dzConformal μ G p := by
  have hre : (fun q => (F q).re) =ᶠ[𝓝 p] fun q => (G q).re :=
    h.mono fun q hq => congrArg Complex.re hq
  have him : (fun q => (F q).im) =ᶠ[𝓝 p] fun q => (G q).im :=
    h.mono fun q hq => congrArg Complex.im hq
  apply Complex.ext
  · rw [dzConformal_re, dzConformal_re]
    unfold dxConformal dyConformal
    rw [directional_congr (directions 0) hre, directional_congr (directions 1) him]
  · rw [dzConformal_im, dzConformal_im]
    unfold dxConformal dyConformal
    rw [directional_congr (directions 0) him, directional_congr (directions 1) hre]

theorem dbarConformal_congr {μ : ℝ} {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (h : F =ᶠ[𝓝 p] G) : dbarConformal μ F p = dbarConformal μ G p := by
  have hre : (fun q => (F q).re) =ᶠ[𝓝 p] fun q => (G q).re :=
    h.mono fun q hq => congrArg Complex.re hq
  have him : (fun q => (F q).im) =ᶠ[𝓝 p] fun q => (G q).im :=
    h.mono fun q hq => congrArg Complex.im hq
  apply Complex.ext
  · rw [dbarConformal_re, dbarConformal_re]
    unfold dxConformal dyConformal
    rw [directional_congr (directions 0) hre, directional_congr (directions 1) him]
  · rw [dbarConformal_im, dbarConformal_im]
    unfold dxConformal dyConformal
    rw [directional_congr (directions 0) him, directional_congr (directions 1) hre]

/-- `C²`/`C¹` regularity bundle on an open set `S` for all concrete Wirtinger, frame-defect,
and Weyl scalars constructed from `C³` metric potentials `(U, V, a, Y, lam)`. -/
theorem coulombFrameDefect_regularity_on_open
    (μ Λ : ℝ) {S : Set OrbitPlane} (hO : IsOpen S)
    {U V a Y lam : OrbitPlane → ℝ}
    (hU3 : ContDiffOn ℝ 3 U S) (hV3 : ContDiffOn ℝ 3 V S)
    (ha3 : ContDiffOn ℝ 3 a S) (hY3 : ContDiffOn ℝ 3 Y S) (hlam3 : ContDiffOn ℝ 3 lam S)
    (hUne : ∀ q ∈ S, U q ≠ 0) (hVne : ∀ q ∈ S, V q ≠ 0) :
    ComplexContDiffOn 2 (wirtingerAreaGrad μ U V) S ∧
    ComplexContDiffOn 2 (wirtingerRatioGrad μ U V) S ∧
    ComplexContDiffOn 2 (wirtingerTwist μ V Y) S ∧
    ContDiffOn ℝ 2 (wirtingerCosmoWeightSq μ Λ U V a) S ∧
    ComplexContDiffOn 2 (coulombBoostDrift μ V Y lam) S ∧
    ComplexContDiffOn 2 (coulombShearA μ U V Y lam) S ∧
    ComplexContDiffOn 2 (coulombShearC μ U V Y lam) S ∧
    ComplexContDiffOn 2 (wirtingerSelfDualWeyl μ Λ U V a Y) S ∧
    ComplexContDiffOn 2 (coulombFrameDefectT1 μ U V a Y lam) S ∧
    ComplexContDiffOn 2 (coulombFrameDefectT2 μ U V a Y lam) S ∧
    ComplexContDiffOn 1 (coulombWeylNp μ U V a Y lam) S ∧
    ComplexContDiffOn 1 (coulombWeylNm μ U V a Y lam) S ∧
    ComplexContDiffOn 1 (coulombTypeDDefectMp μ Λ U V a Y lam) S ∧
    ComplexContDiffOn 1 (coulombTypeDDefectMm μ Λ U V a Y lam) S := by
  have hU2 : ContDiffOn ℝ 2 U S := hU3.of_le (by norm_num)
  have hV2 : ContDiffOn ℝ 2 V S := hV3.of_le (by norm_num)
  have ha2 : ContDiffOn ℝ 2 a S := ha3.of_le (by norm_num)
  have hlam2 : ContDiffOn ℝ 2 lam S := hlam3.of_le (by norm_num)
  have hdzU : ComplexContDiffOn 2 (dzConformal μ (fun q => (U q : ℂ))) S :=
    (ComplexContDiffOn.ofReal hU3).dz μ hO
  have hdzV : ComplexContDiffOn 2 (dzConformal μ (fun q => (V q : ℂ))) S :=
    (ComplexContDiffOn.ofReal hV3).dz μ hO
  have hdzY : ComplexContDiffOn 2 (dzConformal μ (fun q => (Y q : ℂ))) S :=
    (ComplexContDiffOn.ofReal hY3).dz μ hO
  have hdza : ComplexContDiffOn 2 (dzConformal μ (fun q => (a q : ℂ))) S :=
    (ComplexContDiffOn.ofReal ha3).dz μ hO
  have hdbara : ComplexContDiffOn 2 (dbarConformal μ (fun q => (a q : ℂ))) S :=
    (ComplexContDiffOn.ofReal ha3).dbar μ hO
  have hdzlam : ComplexContDiffOn 2 (dzConformal μ (fun q => (lam q : ℂ))) S :=
    (ComplexContDiffOn.ofReal hlam3).dz μ hO
  have hL : ComplexContDiffOn 2 (wirtingerAreaGrad μ U V) S :=
    (hdzU.div_ofReal hU2 hUne).add (hdzV.div_ofReal hV2 hVne)
  have hSz : ComplexContDiffOn 2 (wirtingerRatioGrad μ U V) S :=
    (hdzV.div_ofReal hV2 hVne).sub (hdzU.div_ofReal hU2 hUne)
  have hjz : ComplexContDiffOn 2 (wirtingerTwist μ V Y) S := by
    have hfn : wirtingerTwist μ V Y =
        fun q => dzConformal μ (fun r => (Y r : ℂ)) q / (((V q) ^ 2 : ℝ) : ℂ) := by
      funext q; unfold wirtingerTwist; push_cast; rfl
    rw [hfn]
    exact hdzY.div_ofReal (hV2.pow 2) (fun q hq => pow_ne_zero 2 (hVne q hq))
  have hexp2a : ContDiffOn ℝ 2 (fun q => Real.exp (2 * a q)) S :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul ha2)
  have hexpm2a : ContDiffOn ℝ 2 (fun q => Real.exp (-(2 * a q))) S :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul ha2).neg
  have hexplam : ContDiffOn ℝ 2 (fun q => Real.exp (lam q)) S :=
    Real.contDiff_exp.comp_contDiffOn hlam2
  have hexpnlam : ContDiffOn ℝ 2 (fun q => Real.exp (-lam q)) S :=
    Real.contDiff_exp.comp_contDiffOn hlam2.neg
  have hn2 : ContDiffOn ℝ 2 (wirtingerCosmoWeightSq μ Λ U V a) S := by
    have hfn : wirtingerCosmoWeightSq μ Λ U V a =
        fun q => (wirtingerAreaGrad μ U V q).re ^ 2 + (wirtingerAreaGrad μ U V q).im ^ 2 +
          (Λ / 3) * Real.exp (2 * a q) := by
      funext q; unfold wirtingerCosmoWeightSq; simp [Complex.normSq_apply, sq]
    rw [hfn]
    exact ((hL.1.pow 2).add (hL.2.pow 2)).add (contDiffOn_const.mul hexp2a)
  have hbeta : ComplexContDiffOn 2 (coulombBoostDrift μ V Y lam) S :=
    ((ComplexContDiffOn.const 2 Complex.I S).mul hjz).add hdzlam
  have hA : ComplexContDiffOn 2 (coulombShearA μ U V Y lam) S :=
    (ComplexContDiffOn.ofReal hexpnlam).mul (hSz.add ((ComplexContDiffOn.const 2 Complex.I S).mul hjz))
  have hC : ComplexContDiffOn 2 (coulombShearC μ U V Y lam) S :=
    (ComplexContDiffOn.ofReal hexplam).mul
      (hSz.conj.add ((ComplexContDiffOn.const 2 Complex.I S).mul hjz.conj))
  have hE : ComplexContDiffOn 2 (wirtingerSelfDualWeyl μ Λ U V a Y) S :=
    (ComplexContDiffOn.ofReal hexpm2a).mul
      ((ComplexContDiffOn.ofReal hn2).sub
        ((hSz.add ((ComplexContDiffOn.const 2 Complex.I S).mul hjz)).mul
          (hSz.conj.add ((ComplexContDiffOn.const 2 Complex.I S).mul hjz.conj))))
  have hT1 : ComplexContDiffOn 2 (coulombFrameDefectT1 μ U V a Y lam) S :=
    ((((ComplexContDiffOn.const 2 2 S).mul hdbara).add hbeta.conj).sub hL.conj).sub hA
  have hT2 : ComplexContDiffOn 2 (coulombFrameDefectT2 μ U V a Y lam) S :=
    ((((ComplexContDiffOn.const 2 2 S).mul hdza).sub hbeta).sub hL).sub hC
  have hNp : ComplexContDiffOn 1 (coulombWeylNp μ U V a Y lam) S :=
    ((ComplexContDiffOn.const 1 (-(2 / 3 : ℂ)) S).mul
      (ComplexContDiffOn.ofReal (hexpm2a.of_le (by norm_num)))).mul
      ((hA.dz μ hO).sub
        (((((ComplexContDiffOn.const 1 2 S).mul (hdza.of_le (by decide))).sub
            (hbeta.of_le (by decide))).sub (hL.of_le (by decide))).mul (hA.of_le (by decide))))
  have hNm : ComplexContDiffOn 1 (coulombWeylNm μ U V a Y lam) S :=
    ((ComplexContDiffOn.const 1 (-(2 / 3 : ℂ)) S).mul
      (ComplexContDiffOn.ofReal (hexpm2a.of_le (by norm_num)))).mul
      ((hC.dbar μ hO).sub
        (((((ComplexContDiffOn.const 1 2 S).mul (hdbara.of_le (by decide))).add
            (hbeta.conj.of_le (by decide))).sub (hL.conj.of_le (by decide))).mul (hC.of_le (by decide))))
  have hMp : ComplexContDiffOn 1 (coulombTypeDDefectMp μ Λ U V a Y lam) S :=
    hNp.add (hE.of_le (by decide))
  have hMm : ComplexContDiffOn 1 (coulombTypeDDefectMm μ Λ U V a Y lam) S :=
    hNm.add (hE.of_le (by decide))
  exact ⟨hL, hSz, hjz, hn2, hbeta, hA, hC, hE, hT1, hT2, hNp, hNm, hMp, hMm⟩

private theorem l3_algebra
    (e2a Lam az L Lb A C beta Np E ReE ImE : ℂ)
    (hE_split : ReE + Complex.I * ImE = E)
    (hB5 : A * C = L * Lb + (Lam / 3) * e2a - e2a * E) :
    (1 / 2 : ℂ) * e2a * (ReE - Lam / 3) +
      (Complex.I / 2) * e2a * ImE -
      (-(1 / 2 : ℂ) * Lam * e2a - L * Lb) -
      ((2 * az - beta - L) * A - (3 / 2 : ℂ) * e2a * Np) =
    (3 / 2 : ℂ) * e2a * (Np + E) - A * (2 * az - beta - L - C) := by
  linear_combination (1 / 2 : ℂ) * e2a * hE_split - hB5

private theorem l4_algebra
    (e2a Lam azb L Lb A C betab Nm E ReE ImE : ℂ)
    (hE_split : ReE + Complex.I * ImE = E)
    (hB5 : A * C = L * Lb + (Lam / 3) * e2a - e2a * E) :
    (1 / 2 : ℂ) * e2a * (ReE - Lam / 3) -
      (-(Complex.I / 2) * e2a * ImE) -
      (-(1 / 2 : ℂ) * Lam * e2a - L * Lb) -
      ((2 * azb + betab - Lb) * C - (3 / 2 : ℂ) * e2a * Nm) =
    (3 / 2 : ℂ) * e2a * (Nm + E) - C * (2 * azb + betab - Lb - A) := by
  linear_combination (1 / 2 : ℂ) * e2a * hE_split - hB5

private theorem eqI_from_l1_l3_l4_algebra
    (e2a azb L Lb A Ab C betab Mp Mm E T₁ T₂ dzT₁ dbarT₂ n2 : ℂ)
    (hL3 : dzT₁ = (3 / 2 : ℂ) * e2a * Mp - A * T₂)
    (hL4 : dbarT₂ = (3 / 2 : ℂ) * e2a * Mm - C * T₁)
    (hB5 : A * C = n2 - e2a * E) :
    ((3 / 2 : ℂ) *
        ((e2a * (2 * azb)) * Mp +
          e2a * (-(2 * azb + betab + (1 / 2 : ℂ) * Lb) * Mp +
            (3 / 2 : ℂ) * A * Mm + E * T₁)) -
      ((-betab * A - (1 / 2 : ℂ) * (Lb * A + L * Ab)) * T₂ + A * dbarT₂)) +
      (betab + (1 / 2 : ℂ) * Lb) * dzT₁ =
    (1 / 2 : ℂ) * A * dbarT₂ + (1 / 2 : ℂ) * L * Ab * T₂ + (3 / 2 : ℂ) * n2 * T₁ := by
  rw [hL3, hL4]
  linear_combination (3 / 2 : ℂ) * T₁ * hB5

private theorem eqII_from_l2_l3_l4_algebra
    (e2a az L Lb A C Cb beta Mp Mm E T₁ T₂ dzT₁ dbarT₂ n2 : ℂ)
    (hL3 : dzT₁ = (3 / 2 : ℂ) * e2a * Mp - A * T₂)
    (hL4 : dbarT₂ = (3 / 2 : ℂ) * e2a * Mm - C * T₁)
    (hB5 : A * C = n2 - e2a * E) :
    ((3 / 2 : ℂ) *
        ((e2a * (2 * az)) * Mm +
          e2a * (-(2 * az - beta + (1 / 2 : ℂ) * L) * Mm +
            (3 / 2 : ℂ) * C * Mp + E * T₂)) -
      ((beta * C - (1 / 2 : ℂ) * (L * C + Lb * Cb)) * T₁ + C * dzT₁)) +
      ((1 / 2 : ℂ) * L - beta) * dbarT₂ =
    (1 / 2 : ℂ) * C * dzT₁ + (1 / 2 : ℂ) * Lb * Cb * T₁ + (3 / 2 : ℂ) * n2 * T₂ := by
  rw [hL3, hL4]
  linear_combination (3 / 2 : ℂ) * T₂ * hB5

/-- **Direct Einstein + Virasoro + Coulomb Derivation of `(B1)–(B5)`, `(L1)–(L4)`, `(I)–(II)`,
and the Universal Complex Weyl Bochner Identity**:
On any open domain `S ⊆ OrbitPlane` (`μ ≠ 0`) where `(U, V, a, Y, lam)` are `C³` with
`U ≠ 0`, `V ≠ 0` and solve `(conformalEqV, conformalEqU, conformalEqY, conformalEqA,
virasoroSym, virasoroIm, coulombGaugeEq) = 0`, the concrete definitions
`E = wirtingerSelfDualWeyl μ Λ U V a Y`, `Np = coulombWeylNp μ U V a Y lam`,
`Nm = coulombWeylNm μ U V a Y lam`, `Mp = coulombTypeDDefectMp μ Λ U V a Y lam`,
`Mm = coulombTypeDDefectMm μ Λ U V a Y lam`, `T₁ = coulombFrameDefectT1 μ U V a Y lam`, and
`T₂ = coulombFrameDefectT2 μ U V a Y lam` satisfy:
1. `(B1)` `∂_μ E = (3/2)(N₊ C - L E)` and `∂̄_μ E = (3/2)(N₋ A - L̄ E)`;
2. `(B2)` `∂̄_μ N₊ = -(2 ∂̄_μ a + β̄) N₊ + (1/2)(E A - L̄ N₊)` and
   `∂_μ N₋ = -(2 ∂_μ a - β) N₋ + (1/2)(E C - L N₋)`;
3. `(L3)–(L4)` `∂_μ T₁ = (3/2) e^{2a} M₊ - A T₂` and `∂̄_μ T₂ = (3/2) e^{2a} M₋ - C T₁`;
4. `(I)–(II)` the `E = 0`-free second-order linear elliptic frame-defect PDEs;
5. `(Bochner)` `4 ∂_μ ∂̄_μ E + 6 (L̄ ∂_μ E + L ∂̄_μ E) = e^{2a} (4 Λ E - 3 E² - 9 N₊ N₋)` and its
   `ρ³`-weighted real/imaginary divergence laws. -/
theorem einstein_implies_full_frame_defect_and_bochner_system
    {μ Λ : ℝ} (hμ : μ ≠ 0) {S : Set OrbitPlane} (hO : IsOpen S)
    {U V a Y lam : OrbitPlane → ℝ}
    (hU3 : ContDiffOn ℝ 3 U S) (hV3 : ContDiffOn ℝ 3 V S)
    (ha3 : ContDiffOn ℝ 3 a S) (hY3 : ContDiffOn ℝ 3 Y S) (hlam3 : ContDiffOn ℝ 3 lam S)
    (hUne : ∀ q ∈ S, U q ≠ 0) (hVne : ∀ q ∈ S, V q ≠ 0)
    (heqV : ∀ q ∈ S, conformalEqV μ Λ U V a Y q = 0)
    (heqU : ∀ q ∈ S, conformalEqU μ Λ U V a Y q = 0)
    (heqY : ∀ q ∈ S, conformalEqY μ U V Y q = 0)
    (heqA : ∀ q ∈ S, conformalEqA μ U V a Y q = 0)
    (hvirS : ∀ q ∈ S, virasoroSym μ U V a Y q = 0)
    (hvirI : ∀ q ∈ S, virasoroIm μ U V a Y q = 0)
    (hCoul : ∀ q ∈ S, coulombGaugeEq μ V Y lam q = 0) :
    let L := wirtingerAreaGrad μ U V
    let n2 := wirtingerCosmoWeightSq μ Λ U V a
    let beta := coulombBoostDrift μ V Y lam
    let A := coulombShearA μ U V Y lam
    let C := coulombShearC μ U V Y lam
    let E := wirtingerSelfDualWeyl μ Λ U V a Y
    let Np := coulombWeylNp μ U V a Y lam
    let Nm := coulombWeylNm μ U V a Y lam
    let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
    let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
    let T₁ := coulombFrameDefectT1 μ U V a Y lam
    let T₂ := coulombFrameDefectT2 μ U V a Y lam
    ∀ p ∈ S,
      (dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p) ∧
       dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p)) ∧
      (dbarConformal μ Np p =
        -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p)) * Np p +
          (1 / 2 : ℂ) * (E p * A p - starRingEnd ℂ (L p) * Np p) ∧
       dzConformal μ Nm p =
        -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p) * Nm p +
          (1 / 2 : ℂ) * (E p * C p - L p * Nm p)) ∧
      (dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p ∧
       dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) ∧
      (dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p ∧
       dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) ∧
      (4 * dzConformal μ (dbarConformal μ E) p +
          6 * (starRingEnd ℂ (L p) * dzConformal μ E p + L p * dbarConformal μ E p) =
        (Real.exp (2 * a p) : ℂ) * (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p) ∧
       weightedDivergence directions (conformalWeights μ)
          (weylBochnerGradRe (fun q => U q * V q) E) p =
        (U p * V p) ^ 3 * Real.exp (2 * a p) *
          (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).re ∧
       weightedDivergence directions (conformalWeights μ)
          (weylBochnerGradIm (fun q => U q * V q) E) p =
        (U p * V p) ^ 3 * Real.exp (2 * a p) *
          (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).im) := by
  dsimp only
  set L := wirtingerAreaGrad μ U V
  set Sz := wirtingerRatioGrad μ U V
  set jz := wirtingerTwist μ V Y
  set n2 := wirtingerCosmoWeightSq μ Λ U V a
  set beta := coulombBoostDrift μ V Y lam
  set A := coulombShearA μ U V Y lam
  set C := coulombShearC μ U V Y lam
  set E := wirtingerSelfDualWeyl μ Λ U V a Y
  set Np := coulombWeylNp μ U V a Y lam
  set Nm := coulombWeylNm μ U V a Y lam
  set Mp := coulombTypeDDefectMp μ Λ U V a Y lam
  set Mm := coulombTypeDDefectMm μ Λ U V a Y lam
  set T₁ := coulombFrameDefectT1 μ U V a Y lam
  set T₂ := coulombFrameDefectT2 μ U V a Y lam
  rcases coulombFrameDefect_regularity_on_open μ Λ hO hU3 hV3 ha3 hY3 hlam3 hUne hVne with
    ⟨hL2, _hSz2, _hjz2, hn2_2, hbeta2, hA2, hC2, hE2, hT1_2, hT2_2, hNp1, hNm1, hMp1, hMm1⟩
  have hdza2 : ComplexContDiffOn 2 (dzConformal μ (fun q => (a q : ℂ))) S :=
    (ComplexContDiffOn.ofReal ha3).dz μ hO
  have hdbara2 : ComplexContDiffOn 2 (dbarConformal μ (fun q => (a q : ℂ))) S :=
    (ComplexContDiffOn.ofReal ha3).dbar μ hO
  -- Pointwise 1-jet package at any q ∈ S:
  have h1jet : ∀ q ∈ S,
      (dzConformal μ (fun r => starRingEnd ℂ (L r)) q =
        -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a q) : ℂ) - L q * starRingEnd ℂ (L q)) ∧
      (dbarConformal μ L q =
        -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a q) : ℂ) - L q * starRingEnd ℂ (L q)) ∧
      (dzConformal μ L q =
        2 * dzConformal μ (fun r => (a r : ℂ)) q * L q -
          (1 / 2 : ℂ) * ((L q) ^ 2 + A q * starRingEnd ℂ (C q))) ∧
      (dbarConformal μ (fun r => starRingEnd ℂ (L r)) q =
        2 * dbarConformal μ (fun r => (a r : ℂ)) q * starRingEnd ℂ (L q) -
          (1 / 2 : ℂ) * ((starRingEnd ℂ (L q)) ^ 2 + starRingEnd ℂ (A q) * C q)) ∧
      (2 * dzConformal μ (dbarConformal μ (fun r => (a r : ℂ))) q =
        (1 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * (((E q).re : ℂ) - (Λ : ℂ) / 3)) ∧
      (dzConformal μ (fun r => starRingEnd ℂ (beta r)) q =
        (Complex.I / 2) * (Real.exp (2 * a q) : ℂ) * ((E q).im : ℂ) ∧
       dbarConformal μ beta q =
        -(Complex.I / 2) * (Real.exp (2 * a q) : ℂ) * ((E q).im : ℂ)) ∧
      (dbarConformal μ A q =
        -starRingEnd ℂ (beta q) * A q -
          (1 / 2 : ℂ) * (starRingEnd ℂ (L q) * A q + L q * starRingEnd ℂ (A q)) ∧
       dzConformal μ C q =
        beta q * C q -
          (1 / 2 : ℂ) * (L q * C q + starRingEnd ℂ (L q) * starRingEnd ℂ (C q))) := by
    intro q hq
    have hnh := hO.mem_nhds hq
    have hU2q : ContDiffAt ℝ 2 U q := (hU3.contDiffAt hnh).of_le (by norm_num)
    have hV2q : ContDiffAt ℝ 2 V q := (hV3.contDiffAt hnh).of_le (by norm_num)
    have ha2q : ContDiffAt ℝ 2 a q := (ha3.contDiffAt hnh).of_le (by norm_num)
    have hY2q : ContDiffAt ℝ 2 Y q := (hY3.contDiffAt hnh).of_le (by norm_num)
    have hlam2q : ContDiffAt ℝ 2 lam q := (hlam3.contDiffAt hnh).of_le (by norm_num)
    have hCq : conformalLaplacian μ lam q =
        2 * μ⁻¹ *
          ((dxConformal V q / V q) * (dyConformal Y q / (V q) ^ 2) -
            (dyConformal V q / V q) * (dxConformal Y q / (V q) ^ 2)) :=
      sub_eq_zero.mp (hCoul q hq)
    rcases conformal_wirtinger_b3_b4_of_einstein hμ hU2q hV2q ha2q hY2q hlam2q
      (hUne q hq) (hVne q hq) (heqV q hq) (heqU q hq) (heqY q hq) (heqA q hq) hCq with
      ⟨hB4a, hB4b, hCb, _, hB3⟩
    have hdbarL : dbarConformal μ L q =
        -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a q) : ℂ) - L q * starRingEnd ℂ (L q) := by
      have h1 : L = fun r => starRingEnd ℂ (starRingEnd ℂ (L r)) :=
        funext fun r => (starRingEnd_self_apply _).symm
      conv_lhs => rw [h1]
      rw [dbarConformal_conj]; dsimp only [L] at hB4a ⊢; rw [hB4a]
      simp only [map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    have hdzL0 := virasoro_dz_areaGrad_identity (a := a) (Y := Y) hμ hU2q hV2q
      (hUne q hq) (hVne q hq)
    rw [hvirS q hq, hvirI q hq] at hdzL0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_div, sub_zero] at hdzL0
    have hcross := coulombShear_conj_cross_eq μ U V Y lam q
    have hdzL : dzConformal μ L q =
        2 * dzConformal μ (fun r => (a r : ℂ)) q * L q -
          (1 / 2 : ℂ) * ((L q) ^ 2 + A q * starRingEnd ℂ (C q)) := by
      dsimp only [L, A, C]; rw [hdzL0, hcross.1]; ring
    have hdbarLb : dbarConformal μ (fun r => starRingEnd ℂ (L r)) q =
        2 * dbarConformal μ (fun r => (a r : ℂ)) q * starRingEnd ℂ (L q) -
          (1 / 2 : ℂ) * ((starRingEnd ℂ (L q)) ^ 2 + starRingEnd ℂ (A q) * C q) := by
      rw [dbarConformal_conj, hdzL]
      have hdza_c : starRingEnd ℂ (dzConformal μ (fun r => (a r : ℂ)) q) =
          dbarConformal μ (fun r => (a r : ℂ)) q := by
        rw [← dbarConformal_conj]
        have : (fun r => starRingEnd ℂ ((a r : ℂ))) = fun r => (a r : ℂ) :=
          funext fun r => Complex.conj_ofReal _
        rw [this]
      simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat,
        starRingEnd_self_apply, hdza_c]
    exact ⟨hB4a, hdbarL, hdzL, hdbarLb, hB4b, hCb, hB3⟩
  -- Prove (B1_z), (B1_zb), (L3), (L4) at every q ∈ S:
  have hB1_L34 : ∀ q ∈ S,
      dzConformal μ E q = (3 / 2 : ℂ) * (Np q * C q - L q * E q) ∧
      dbarConformal μ E q = (3 / 2 : ℂ) * (Nm q * A q - starRingEnd ℂ (L q) * E q) ∧
      dzConformal μ T₁ q = (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mp q - A q * T₂ q ∧
      dbarConformal μ T₂ q = (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mm q - C q * T₁ q := by
    intro q hq
    rcases h1jet q hq with ⟨hB4a, hdbarL, hdzL, hdbarLb, hB4b, ⟨hCb_zb, hCb_z⟩, ⟨hB3A, hB3C⟩⟩
    have ha_d : DifferentiableAt ℝ a q :=
      (ha3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
    have h2a_d : DifferentiableAt ℝ (fun r => 2 * a r) q :=
      (differentiableAt_const 2).fun_mul ha_d
    have hm2a_d : DifferentiableAt ℝ (fun r => -(2 * a r)) q := h2a_d.fun_neg
    have he2a_cd : ComplexDiffAt (fun r => (Real.exp (2 * a r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp q h2a_d)
    have hem2a_cd : ComplexDiffAt (fun r => (Real.exp (-(2 * a r)) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp q hm2a_d)
    have hL_cd := hL2.complexDiffAt (by decide) hO hq
    have hn2_cd : ComplexDiffAt (fun r => (n2 r : ℂ)) q :=
      ComplexDiffAt.ofReal ((hn2_2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
    have hA_cd := hA2.complexDiffAt (by decide) hO hq
    have hC_cd := hC2.complexDiffAt (by decide) hO hq
    have hbeta_cd := hbeta2.complexDiffAt (by decide) hO hq
    have hdza_cd := hdza2.complexDiffAt (by decide) hO hq
    have hdbara_cd := hdbara2.complexDiffAt (by decide) hO hq
    have hdz_2a : dzConformal μ (fun r => ((2 * a r : ℝ) : ℂ)) q =
        2 * dzConformal μ (fun r => (a r : ℂ)) q := by
      have : (fun r => ((2 * a r : ℝ) : ℂ)) = fun r => (2 : ℂ) * (a r : ℂ) := by
        funext r; push_cast; rfl
      rw [this, dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal ha_d)]
    have hdbar_2a : dbarConformal μ (fun r => ((2 * a r : ℝ) : ℂ)) q =
        2 * dbarConformal μ (fun r => (a r : ℂ)) q := by
      have : (fun r => ((2 * a r : ℝ) : ℂ)) = fun r => (2 : ℂ) * (a r : ℂ) := by
        funext r; push_cast; rfl
      rw [this, dbarConformal_const_mul μ 2 (ComplexDiffAt.ofReal ha_d)]
    have hdz_em2a : dzConformal μ (fun r => (Real.exp (-(2 * a r)) : ℂ)) q =
        -2 * dzConformal μ (fun r => (a r : ℂ)) q * (Real.exp (-(2 * a q)) : ℂ) := by
      rw [dzConformal_exp_ofReal μ hm2a_d]
      have : (fun r => ((-(2 * a r) : ℝ) : ℂ)) = fun r => -((2 * a r : ℝ) : ℂ) := by
        funext r; push_cast; rfl
      rw [this, dzConformal_neg, hdz_2a]; ring
    have hdbar_em2a : dbarConformal μ (fun r => (Real.exp (-(2 * a r)) : ℂ)) q =
        -2 * dbarConformal μ (fun r => (a r : ℂ)) q * (Real.exp (-(2 * a q)) : ℂ) := by
      rw [dbarConformal_exp_ofReal μ hm2a_d]
      have : (fun r => ((-(2 * a r) : ℝ) : ℂ)) = fun r => -((2 * a r : ℝ) : ℂ) := by
        funext r; push_cast; rfl
      rw [this, dbarConformal_neg, hdbar_2a]; ring
    have hn2_fn : (fun r => (n2 r : ℂ)) =
        fun r => L r * starRingEnd ℂ (L r) + ((Λ : ℂ) / 3) * (Real.exp (2 * a r) : ℂ) := by
      funext r; dsimp only [n2, L]; unfold wirtingerCosmoWeightSq
      rw [Complex.ofReal_add, ← Complex.mul_conj (wirtingerAreaGrad μ U V r), Complex.ofReal_mul]
      push_cast; ring
    have hdz_n2 : dzConformal μ (fun r => (n2 r : ℂ)) q =
        (2 * dzConformal μ (fun r => (a r : ℂ)) q - (3 / 2 : ℂ) * L q) * (n2 q : ℂ) -
          (1 / 2 : ℂ) * (A q * starRingEnd ℂ (C q)) * starRingEnd ℂ (L q) := by
      rw [hn2_fn,
        dzConformal_add μ (hL_cd.mul hL_cd.conj) ((ComplexDiffAt.const _ q).mul he2a_cd),
        dzConformal_mul μ hL_cd hL_cd.conj,
        dzConformal_const_mul μ ((Λ : ℂ) / 3) he2a_cd,
        dzConformal_exp_ofReal μ h2a_d, hdz_2a, hdzL, hB4a, congrFun hn2_fn q]
      ring
    have hdbar_n2 : dbarConformal μ (fun r => (n2 r : ℂ)) q =
        (2 * dbarConformal μ (fun r => (a r : ℂ)) q - (3 / 2 : ℂ) * starRingEnd ℂ (L q)) *
            (n2 q : ℂ) -
          (1 / 2 : ℂ) * (starRingEnd ℂ (A q) * C q) * L q := by
      rw [hn2_fn,
        dbarConformal_add μ (hL_cd.mul hL_cd.conj) ((ComplexDiffAt.const _ q).mul he2a_cd),
        dbarConformal_mul μ hL_cd hL_cd.conj,
        dbarConformal_const_mul μ ((Λ : ℂ) / 3) he2a_cd,
        dbarConformal_exp_ofReal μ h2a_d, hdbar_2a, hdbarL, hdbarLb, congrFun hn2_fn q]
      ring
    have hE_fn : E = fun r => (Real.exp (-(2 * a r)) : ℂ) * ((n2 r : ℂ) - A r * C r) := by
      funext r
      have hb5 := coulombShear_mul_eq_b5 μ Λ U V a Y lam r
      have hexp : Real.exp (-(2 * a r)) * Real.exp (2 * a r) = 1 := by
        rw [← Real.exp_add]; simp
      have hexpC : (Real.exp (-(2 * a r)) : ℂ) * (Real.exp (2 * a r) : ℂ) = 1 := by
        exact_mod_cast hexp
      dsimp only [E, n2, A, C]
      linear_combination (Real.exp (-(2 * a r)) : ℂ) * hb5 - E r * hexpC
    have hexp_inv : (Real.exp (2 * a q) : ℂ) * (Real.exp (-(2 * a q)) : ℂ) = 1 := by
      have h : Real.exp (2 * a q) * Real.exp (-(2 * a q)) = 1 := by rw [← Real.exp_add]; simp
      exact_mod_cast h
    have hdzA := coulombWeylNp_unfold_dzA μ U V a Y lam q
    have hdbarC := coulombWeylNm_unfold_dbarC μ U V a Y lam q
    have hB1z : dzConformal μ E q = (3 / 2 : ℂ) * (Np q * C q - L q * E q) := by
      conv_lhs => rw [hE_fn]
      rw [dzConformal_mul μ hem2a_cd (hn2_cd.sub (hA_cd.mul hC_cd)),
        hdz_em2a, dzConformal_sub μ hn2_cd (hA_cd.mul hC_cd),
        dzConformal_mul μ hA_cd hC_cd, hdz_n2, hdzA, hB3C]
      exact b1_dz_algebra (Real.exp (-(2 * a q)) : ℂ) (Real.exp (2 * a q) : ℂ) (Λ : ℂ)
        (dzConformal μ (fun r => (a r : ℂ)) q) (L q) (starRingEnd ℂ (L q))
        (A q) (C q) (starRingEnd ℂ (C q)) (beta q) (Np q) (n2 q : ℂ) (E q)
        hexp_inv (congrFun hn2_fn q) (congrFun hE_fn q)
    have hB1zb : dbarConformal μ E q =
        (3 / 2 : ℂ) * (Nm q * A q - starRingEnd ℂ (L q) * E q) := by
      conv_lhs => rw [hE_fn]
      rw [dbarConformal_mul μ hem2a_cd (hn2_cd.sub (hA_cd.mul hC_cd)),
        hdbar_em2a, dbarConformal_sub μ hn2_cd (hA_cd.mul hC_cd),
        dbarConformal_mul μ hA_cd hC_cd, hdbar_n2, hB3A, hdbarC]
      exact b1_dbar_algebra (Real.exp (-(2 * a q)) : ℂ) (Real.exp (2 * a q) : ℂ) (Λ : ℂ)
        (dbarConformal μ (fun r => (a r : ℂ)) q) (L q) (starRingEnd ℂ (L q))
        (A q) (starRingEnd ℂ (A q)) (C q) (starRingEnd ℂ (beta q)) (Nm q) (n2 q : ℂ) (E q)
        hexp_inv (congrFun hn2_fn q) (congrFun hE_fn q)
    have hE_split : ((E q).re : ℂ) + Complex.I * ((E q).im : ℂ) = E q := by
      linear_combination Complex.re_add_im (E q)
    have hB5_q : A q * C q =
        L q * starRingEnd ℂ (L q) + ((Λ : ℂ) / 3) * (Real.exp (2 * a q) : ℂ) -
          (Real.exp (2 * a q) : ℂ) * E q := by
      rw [← congrFun hn2_fn q]
      exact coulombShear_mul_eq_b5 μ Λ U V a Y lam q
    have hL3 : dzConformal μ T₁ q =
        (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mp q - A q * T₂ q := by
      dsimp only [T₁, Mp, T₂]
      unfold coulombFrameDefectT1 coulombTypeDDefectMp coulombFrameDefectT2
      rw [dzConformal_sub μ
          ((((ComplexDiffAt.const 2 q).mul hdbara_cd).add hbeta_cd.conj).sub hL_cd.conj) hA_cd,
        dzConformal_sub μ (((ComplexDiffAt.const 2 q).mul hdbara_cd).add hbeta_cd.conj) hL_cd.conj,
        dzConformal_add μ ((ComplexDiffAt.const 2 q).mul hdbara_cd) hbeta_cd.conj,
        dzConformal_const_mul μ 2 hdbara_cd,
        hB4b, hCb_zb, hB4a, hdzA]
      dsimp only [A, C, L, beta, Np, E] at hE_split hB5_q ⊢
      exact l3_algebra (Real.exp (2 * a q) : ℂ) (Λ : ℂ)
        (dzConformal μ (fun r => (a r : ℂ)) q)
        (L q) (starRingEnd ℂ (L q)) (A q) (C q) (beta q)
        (Np q) (E q) ((E q).re : ℂ) ((E q).im : ℂ) hE_split hB5_q
    have hL4 : dbarConformal μ T₂ q =
        (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mm q - C q * T₁ q := by
      have ha2q : ContDiffAt ℝ 2 a q := (ha3.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)
      have hcomm_a : 2 * dbarConformal μ (dzConformal μ (fun r => (a r : ℂ))) q =
          (1 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * (((E q).re : ℂ) - (Λ : ℂ) / 3) := by
        rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ ha2q
          (contDiffAt_const (c := (0 : ℝ)))]
        exact hB4b
      dsimp only [T₂, Mm, T₁]
      unfold coulombFrameDefectT2 coulombTypeDDefectMm coulombFrameDefectT1
      rw [dbarConformal_sub μ
          ((((ComplexDiffAt.const 2 q).mul hdza_cd).sub hbeta_cd).sub hL_cd) hC_cd,
        dbarConformal_sub μ (((ComplexDiffAt.const 2 q).mul hdza_cd).sub hbeta_cd) hL_cd,
        dbarConformal_sub μ ((ComplexDiffAt.const 2 q).mul hdza_cd) hbeta_cd,
        dbarConformal_const_mul μ 2 hdza_cd,
        hcomm_a, hCb_z, hdbarL, hdbarC]
      dsimp only [A, C, L, beta, Nm, E] at hE_split hB5_q ⊢
      exact l4_algebra (Real.exp (2 * a q) : ℂ) (Λ : ℂ)
        (dbarConformal μ (fun r => (a r : ℂ)) q)
        (L q) (starRingEnd ℂ (L q)) (A q) (C q) (starRingEnd ℂ (beta q))
        (Nm q) (E q) ((E q).re : ℂ) ((E q).im : ℂ) hE_split hB5_q
    exact ⟨hB1z, hB1zb, hL3, hL4⟩
  -- Now prove (B2_p), (B2_m), (I), (II), and Bochner(E) at p ∈ S!
  intro p hp
  have hnh := hO.mem_nhds hp
  rcases h1jet p hp with ⟨hB4a, hdbarL, hdzL, hdbarLb, hB4b, ⟨hCb_zb, hCb_z⟩, ⟨hB3A, hB3C⟩⟩
  rcases hB1_L34 p hp with ⟨hB1z, hB1zb, hL3, hL4⟩
  have ha2p : ContDiffAt ℝ 2 a p := (ha3.contDiffAt hnh).of_le (by norm_num)
  have ha_d : DifferentiableAt ℝ a p := ha2p.differentiableAt (by decide)
  have h2a_d : DifferentiableAt ℝ (fun r => 2 * a r) p :=
    (differentiableAt_const 2).fun_mul ha_d
  have he2a_cd : ComplexDiffAt (fun r => (Real.exp (2 * a r) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p h2a_d)
  have hL_cd := hL2.complexDiffAt (by decide) hO hp
  have hA_cd := hA2.complexDiffAt (by decide) hO hp
  have hC_cd := hC2.complexDiffAt (by decide) hO hp
  have hE_cd := hE2.complexDiffAt (by decide) hO hp
  have hbeta_cd := hbeta2.complexDiffAt (by decide) hO hp
  have hdza_cd := hdza2.complexDiffAt (by decide) hO hp
  have hdbara_cd := hdbara2.complexDiffAt (by decide) hO hp
  have hNp_cd := hNp1.complexDiffAt le_rfl hO hp
  have hNm_cd := hNm1.complexDiffAt le_rfl hO hp
  have hMp_cd := hMp1.complexDiffAt le_rfl hO hp
  have hMm_cd := hMm1.complexDiffAt le_rfl hO hp
  have hT1_cd := hT1_2.complexDiffAt (by decide) hO hp
  have hT2_cd := hT2_2.complexDiffAt (by decide) hO hp
  have hdz_2a : dzConformal μ (fun r => ((2 * a r : ℝ) : ℂ)) p =
      2 * dzConformal μ (fun r => (a r : ℂ)) p := by
    have : (fun r => ((2 * a r : ℝ) : ℂ)) = fun r => (2 : ℂ) * (a r : ℂ) := by
      funext r; push_cast; rfl
    rw [this, dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal ha_d)]
  have hdbar_2a : dbarConformal μ (fun r => ((2 * a r : ℝ) : ℂ)) p =
      2 * dbarConformal μ (fun r => (a r : ℂ)) p := by
    have : (fun r => ((2 * a r : ℝ) : ℂ)) = fun r => (2 : ℂ) * (a r : ℂ) := by
      funext r; push_cast; rfl
    rw [this, dbarConformal_const_mul μ 2 (ComplexDiffAt.ofReal ha_d)]
  have hdbar_dza : dbarConformal μ (dzConformal μ (fun r => (a r : ℂ))) p =
      (1 / 4 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3) := by
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ ha2p
      (contDiffAt_const (c := (0 : ℝ)))]
    linear_combination (1 / 2 : ℂ) * hB4b
  have hdz_dbara : dzConformal μ (dbarConformal μ (fun r => (a r : ℂ))) p =
      (1 / 4 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3) := by
    linear_combination (1 / 2 : ℂ) * hB4b
  have hE_split : ((E p).re : ℂ) + Complex.I * ((E p).im : ℂ) = E p := by
    linear_combination Complex.re_add_im (E p)
  have hB5_conj : starRingEnd ℂ (A p) * starRingEnd ℂ (C p) =
      L p * starRingEnd ℂ (L p) + ((Λ : ℂ) / 3) * (Real.exp (2 * a p) : ℂ) -
        (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - Complex.I * ((E p).im : ℂ)) := by
    have hb5 := congrArg (starRingEnd ℂ) (coulombShear_mul_eq_b5 μ Λ U V a Y lam p)
    dsimp only [A, C, L, E] at hb5 ⊢
    unfold wirtingerCosmoWeightSq at hb5
    rw [Complex.ofReal_add, ← Complex.mul_conj (wirtingerAreaGrad μ U V p),
      Complex.ofReal_mul] at hb5
    have hEb : starRingEnd ℂ (wirtingerSelfDualWeyl μ Λ U V a Y p) =
        ((wirtingerSelfDualWeyl μ Λ U V a Y p).re : ℂ) -
          Complex.I * ((wirtingerSelfDualWeyl μ Λ U V a Y p).im : ℂ) := by
      apply Complex.ext <;> simp
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, hEb] at hb5
    push_cast at hb5 ⊢
    linear_combination hb5
  have he2a_ne : (Real.exp (2 * a p) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  -- (B2_p) via [dbar, dz] on A:
  have hB2p : dbarConformal μ Np p =
      -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p)) * Np p +
        (1 / 2 : ℂ) * (E p * A p - starRingEnd ℂ (L p) * Np p) := by
    have hcommA : dbarConformal μ (dzConformal μ A) p = dzConformal μ (dbarConformal μ A) p :=
      dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ
        (hA2.1.contDiffAt hnh) (hA2.2.contDiffAt hnh)
    have hdzA_ev : dzConformal μ A =ᶠ[𝓝 p] fun q =>
        (2 * dzConformal μ (fun r => (a r : ℂ)) q - beta q - L q) * A q -
          (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Np q) := by
      filter_upwards [hnh] with q _
      have h := coulombWeylNp_unfold_dzA μ U V a Y lam q
      dsimp only [A, beta, L, Np]; rw [h]; ring
    have hdbarA_ev : dbarConformal μ A =ᶠ[𝓝 p] fun q =>
        -starRingEnd ℂ (beta q) * A q -
          (1 / 2 : ℂ) * (starRingEnd ℂ (L q) * A q + L q * starRingEnd ℂ (A q)) := by
      filter_upwards [hnh] with q hq using (h1jet q hq).2.2.2.2.2.2.1
    rw [dbarConformal_congr hdzA_ev, dzConformal_congr hdbarA_ev] at hcommA
    have hdz_Ab : dzConformal μ (fun q => starRingEnd ℂ (A q)) p =
        -beta p * starRingEnd ℂ (A p) -
          (1 / 2 : ℂ) * (L p * starRingEnd ℂ (A p) + starRingEnd ℂ (L p) * A p) := by
      rw [dzConformal_conj, hB3A]
      simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat,
        starRingEnd_self_apply]
    have h1_cd := (((ComplexDiffAt.const 2 p).mul hdza_cd).sub hbeta_cd).sub hL_cd
    rw [dbarConformal_sub μ (h1_cd.mul hA_cd)
          ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul (he2a_cd.mul hNp_cd)),
      dbarConformal_mul μ h1_cd hA_cd,
      dbarConformal_sub μ (((ComplexDiffAt.const 2 p).mul hdza_cd).sub hbeta_cd) hL_cd,
      dbarConformal_sub μ ((ComplexDiffAt.const 2 p).mul hdza_cd) hbeta_cd,
      dbarConformal_const_mul μ 2 hdza_cd,
      dbarConformal_const_mul μ (3 / 2 : ℂ) (he2a_cd.mul hNp_cd),
      dbarConformal_mul μ he2a_cd hNp_cd,
      dbarConformal_exp_ofReal μ h2a_d, hdbar_2a,
      hdbar_dza, hCb_z, hdbarL, hB3A] at hcommA
    rw [dzConformal_sub μ (hbeta_cd.conj.neg.mul hA_cd)
          ((ComplexDiffAt.const (1 / 2 : ℂ) p).mul
            ((hL_cd.conj.mul hA_cd).add (hL_cd.mul hA_cd.conj))),
      dzConformal_mul μ hbeta_cd.conj.neg hA_cd,
      dzConformal_neg, hCb_zb, coulombWeylNp_unfold_dzA μ U V a Y lam p,
      dzConformal_const_mul μ (1 / 2 : ℂ)
        ((hL_cd.conj.mul hA_cd).add (hL_cd.mul hA_cd.conj)),
      dzConformal_add μ (hL_cd.conj.mul hA_cd) (hL_cd.mul hA_cd.conj),
      dzConformal_mul μ hL_cd.conj hA_cd,
      dzConformal_mul μ hL_cd hA_cd.conj,
      hB4a, coulombWeylNp_unfold_dzA μ U V a Y lam p, hdzL, hdz_Ab] at hcommA
    have hmul_comm :
        (2 * ((1 / 4 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3)) -
            (-(Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ)) -
            (-(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p))) * A p +
          (2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p - L p) *
            (-starRingEnd ℂ (beta p) * A p -
              (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * A p + L p * starRingEnd ℂ (A p))) -
          (3 / 2 : ℂ) * ((2 * dbarConformal μ (fun r => (a r : ℂ)) p * (Real.exp (2 * a p) : ℂ)) * Np p +
            (Real.exp (2 * a p) : ℂ) * dbarConformal μ Np p) =
        -((Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ)) * A p -
          starRingEnd ℂ (beta p) *
            ((2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p - L p) * A p -
              (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Np p) -
          (1 / 2 : ℂ) *
            ((-(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p)) * A p +
              starRingEnd ℂ (L p) *
                ((2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p - L p) * A p -
                  (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Np p) +
              (2 * dzConformal μ (fun r => (a r : ℂ)) p * L p -
                (1 / 2 : ℂ) * ((L p) ^ 2 + A p * starRingEnd ℂ (C p))) * starRingEnd ℂ (A p) +
              L p * (-beta p * starRingEnd ℂ (A p) -
                (1 / 2 : ℂ) * (L p * starRingEnd ℂ (A p) + starRingEnd ℂ (L p) * A p))) := by
      dsimp only [A, C, L, beta, Np] at hcommA ⊢
      linear_combination hcommA
    exact b2_commutator_A_algebra (Real.exp (2 * a p) : ℂ) (Λ : ℂ)
      (dzConformal μ (fun r => (a r : ℂ)) p) (dbarConformal μ (fun r => (a r : ℂ)) p)
      (L p) (starRingEnd ℂ (L p)) (A p) (starRingEnd ℂ (A p)) (starRingEnd ℂ (C p))
      (beta p) (starRingEnd ℂ (beta p)) (Np p) (dbarConformal μ Np p)
      (E p) ((E p).re : ℂ) ((E p).im : ℂ) he2a_ne hE_split hB5_conj hmul_comm
  -- (B2_m) via [dz, dbar] on C:
  have hB2m : dzConformal μ Nm p =
      -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p) * Nm p +
        (1 / 2 : ℂ) * (E p * C p - L p * Nm p) := by
    have hcommC : dzConformal μ (dbarConformal μ C) p = dbarConformal μ (dzConformal μ C) p :=
      (dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ
        (hC2.1.contDiffAt hnh) (hC2.2.contDiffAt hnh)).symm
    have hdbarC_ev : dbarConformal μ C =ᶠ[𝓝 p] fun q =>
        (2 * dbarConformal μ (fun r => (a r : ℂ)) q + starRingEnd ℂ (beta q) -
            starRingEnd ℂ (L q)) * C q -
          (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Nm q) := by
      filter_upwards [hnh] with q _
      have h := coulombWeylNm_unfold_dbarC μ U V a Y lam q
      dsimp only [C, beta, L, Nm]; rw [h]; ring
    have hdzC_ev : dzConformal μ C =ᶠ[𝓝 p] fun q =>
        beta q * C q -
          (1 / 2 : ℂ) * (L q * C q + starRingEnd ℂ (L q) * starRingEnd ℂ (C q)) := by
      filter_upwards [hnh] with q hq using (h1jet q hq).2.2.2.2.2.2.2
    rw [dzConformal_congr hdbarC_ev, dbarConformal_congr hdzC_ev] at hcommC
    have hdbar_Cb : dbarConformal μ (fun q => starRingEnd ℂ (C q)) p =
        starRingEnd ℂ (beta p) * starRingEnd ℂ (C p) -
          (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * starRingEnd ℂ (C p) + L p * C p) := by
      rw [dbarConformal_conj, hB3C]
      simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, starRingEnd_self_apply]
    have h1_cd := (((ComplexDiffAt.const 2 p).mul hdbara_cd).add hbeta_cd.conj).sub hL_cd.conj
    rw [dzConformal_sub μ (h1_cd.mul hC_cd)
          ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul (he2a_cd.mul hNm_cd)),
      dzConformal_mul μ h1_cd hC_cd,
      dzConformal_sub μ (((ComplexDiffAt.const 2 p).mul hdbara_cd).add hbeta_cd.conj) hL_cd.conj,
      dzConformal_add μ ((ComplexDiffAt.const 2 p).mul hdbara_cd) hbeta_cd.conj,
      dzConformal_const_mul μ 2 hdbara_cd,
      dzConformal_const_mul μ (3 / 2 : ℂ) (he2a_cd.mul hNm_cd),
      dzConformal_mul μ he2a_cd hNm_cd,
      dzConformal_exp_ofReal μ h2a_d, hdz_2a,
      hdz_dbara, hCb_zb, hB4a, hB3C] at hcommC
    rw [dbarConformal_sub μ (hbeta_cd.mul hC_cd)
          ((ComplexDiffAt.const (1 / 2 : ℂ) p).mul
            ((hL_cd.mul hC_cd).add (hL_cd.conj.mul hC_cd.conj))),
      dbarConformal_mul μ hbeta_cd hC_cd,
      hCb_z, coulombWeylNm_unfold_dbarC μ U V a Y lam p,
      dbarConformal_const_mul μ (1 / 2 : ℂ)
        ((hL_cd.mul hC_cd).add (hL_cd.conj.mul hC_cd.conj)),
      dbarConformal_add μ (hL_cd.mul hC_cd) (hL_cd.conj.mul hC_cd.conj),
      dbarConformal_mul μ hL_cd hC_cd,
      dbarConformal_mul μ hL_cd.conj hC_cd.conj,
      hdbarL, coulombWeylNm_unfold_dbarC μ U V a Y lam p, hdbarLb, hdbar_Cb] at hcommC
    have hmul_comm :
        (2 * ((1 / 4 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3)) +
            ((Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ)) -
            (-(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p))) * C p +
          (2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) -
              starRingEnd ℂ (L p)) *
            (beta p * C p -
              (1 / 2 : ℂ) * (L p * C p + starRingEnd ℂ (L p) * starRingEnd ℂ (C p))) -
          (3 / 2 : ℂ) * ((2 * dzConformal μ (fun r => (a r : ℂ)) p * (Real.exp (2 * a p) : ℂ)) * Nm p +
            (Real.exp (2 * a p) : ℂ) * dzConformal μ Nm p) =
        (-(Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ)) * C p +
          beta p *
            ((2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) -
                starRingEnd ℂ (L p)) * C p -
              (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Nm p) -
          (1 / 2 : ℂ) *
            ((-(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p)) * C p +
              L p *
                ((2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) -
                    starRingEnd ℂ (L p)) * C p -
                  (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Nm p) +
              (2 * dbarConformal μ (fun r => (a r : ℂ)) p * starRingEnd ℂ (L p) -
                (1 / 2 : ℂ) * ((starRingEnd ℂ (L p)) ^ 2 + starRingEnd ℂ (A p) * C p)) *
                  starRingEnd ℂ (C p) +
              starRingEnd ℂ (L p) * (starRingEnd ℂ (beta p) * starRingEnd ℂ (C p) -
                (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * starRingEnd ℂ (C p) + L p * C p))) := by
      dsimp only [A, C, L, beta, Nm] at hcommC ⊢
      linear_combination hcommC
    exact b2_commutator_C_algebra (Real.exp (2 * a p) : ℂ) (Λ : ℂ)
      (dzConformal μ (fun r => (a r : ℂ)) p) (dbarConformal μ (fun r => (a r : ℂ)) p)
      (L p) (starRingEnd ℂ (L p)) (starRingEnd ℂ (A p)) (C p) (starRingEnd ℂ (C p))
      (beta p) (starRingEnd ℂ (beta p)) (Nm p) (dzConformal μ Nm p)
      (E p) ((E p).re : ℂ) ((E p).im : ℂ) he2a_ne hE_split hB5_conj hmul_comm
  -- (L1) and (L2) at p:
  have hL1 : dbarConformal μ Mp p =
      -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * Mp p +
        (3 / 2 : ℂ) * A p * Mm p + E p * T₁ p := by
    change dbarConformal μ (fun q => Np q + E q) p = _
    rw [dbarConformal_add μ hNp_cd hE_cd, hB2p, hB1zb]
    dsimp only [Mp, Mm, T₁]
    unfold coulombTypeDDefectMp coulombTypeDDefectMm coulombFrameDefectT1
    dsimp only [Np, Nm, E, beta, L, A]; ring
  have hL2 : dzConformal μ Mm p =
      -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p + (1 / 2 : ℂ) * L p) * Mm p +
        (3 / 2 : ℂ) * C p * Mp p + E p * T₂ p := by
    change dzConformal μ (fun q => Nm q + E q) p = _
    rw [dzConformal_add μ hNm_cd hE_cd, hB2m, hB1z]
    dsimp only [Mp, Mm, T₂]
    unfold coulombTypeDDefectMp coulombTypeDDefectMm coulombFrameDefectT2
    dsimp only [Np, Nm, E, beta, L, C]; ring
  -- (I) and (II) at p:
  have hB5_n2 : A p * C p = (n2 p : ℂ) - (Real.exp (2 * a p) : ℂ) * E p :=
    coulombShear_mul_eq_b5 μ Λ U V a Y lam p
  have hEqI : dzConformal μ (dbarConformal μ T₁) p +
      (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
    (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
      (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
      (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p := by
    have hcommT1 : dzConformal μ (dbarConformal μ T₁) p = dbarConformal μ (dzConformal μ T₁) p :=
      (dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ
        (hT1_2.1.contDiffAt hnh) (hT1_2.2.contDiffAt hnh)).symm
    have hL3_ev : dzConformal μ T₁ =ᶠ[𝓝 p] fun q =>
        (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Mp q) - A q * T₂ q := by
      filter_upwards [hnh] with q hq
      rw [(hB1_L34 q hq).2.2.1]; ring
    rw [hcommT1, dbarConformal_congr hL3_ev,
      dbarConformal_sub μ ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul (he2a_cd.mul hMp_cd))
        (hA_cd.mul hT2_cd),
      dbarConformal_const_mul μ (3 / 2 : ℂ) (he2a_cd.mul hMp_cd),
      dbarConformal_mul μ he2a_cd hMp_cd,
      dbarConformal_exp_ofReal μ h2a_d, hdbar_2a,
      dbarConformal_mul μ hA_cd hT2_cd, hL1, hB3A]
    dsimp only [A, C, L, beta, Mp, Mm, E, T₁, T₂, n2] at hL3 hL4 hB5_n2 ⊢
    exact eqI_from_l1_l3_l4_algebra (Real.exp (2 * a p) : ℂ)
      (dbarConformal μ (fun r => (a r : ℂ)) p) (L p) (starRingEnd ℂ (L p))
      (A p) (starRingEnd ℂ (A p)) (C p) (starRingEnd ℂ (beta p))
      (Mp p) (Mm p) (E p) (T₁ p) (T₂ p) (dzConformal μ T₁ p) (dbarConformal μ T₂ p)
      (n2 p : ℂ) hL3 hL4 hB5_n2
  have hEqII : dzConformal μ (dbarConformal μ T₂) p +
      ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
    (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
      (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
      (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p := by
    have hL4_ev : dbarConformal μ T₂ =ᶠ[𝓝 p] fun q =>
        (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Mm q) - C q * T₁ q := by
      filter_upwards [hnh] with q hq
      rw [(hB1_L34 q hq).2.2.2]; ring
    rw [dzConformal_congr hL4_ev,
      dzConformal_sub μ ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul (he2a_cd.mul hMm_cd))
        (hC_cd.mul hT1_cd),
      dzConformal_const_mul μ (3 / 2 : ℂ) (he2a_cd.mul hMm_cd),
      dzConformal_mul μ he2a_cd hMm_cd,
      dzConformal_exp_ofReal μ h2a_d, hdz_2a,
      dzConformal_mul μ hC_cd hT1_cd, hL2, hB3C]
    dsimp only [A, C, L, beta, Mp, Mm, E, T₁, T₂, n2] at hL3 hL4 hB5_n2 ⊢
    exact eqII_from_l2_l3_l4_algebra (Real.exp (2 * a p) : ℂ)
      (dzConformal μ (fun r => (a r : ℂ)) p) (L p) (starRingEnd ℂ (L p))
      (A p) (C p) (starRingEnd ℂ (C p)) (beta p)
      (Mp p) (Mm p) (E p) (T₁ p) (T₂ p) (dzConformal μ T₁ p) (dbarConformal μ T₂ p)
      (n2 p : ℂ) hL3 hL4 hB5_n2
  -- Complex Weyl Bochner identity & ρ³ divergence form:
  have hBochner :
      4 * dzConformal μ (dbarConformal μ E) p +
          6 * (starRingEnd ℂ (L p) * dzConformal μ E p + L p * dbarConformal μ E p) =
        (Real.exp (2 * a p) : ℂ) * (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p) := by
    have hdbarE_ev : dbarConformal μ E =ᶠ[𝓝 p] fun q =>
        (3 / 2 : ℂ) * (Nm q * A q - starRingEnd ℂ (L q) * E q) := by
      filter_upwards [hnh] with q hq using (hB1_L34 q hq).2.1
    have hB5_p : A p * C p =
        L p * starRingEnd ℂ (L p) + ((Λ : ℂ) / 3) * (Real.exp (2 * a p) : ℂ) -
          (Real.exp (2 * a p) : ℂ) * E p := by
      rw [hB5_n2]; dsimp only [n2, L]; unfold wirtingerCosmoWeightSq
      rw [Complex.ofReal_add, ← Complex.mul_conj (wirtingerAreaGrad μ U V p), Complex.ofReal_mul]
      push_cast; ring
    rw [dzConformal_congr hdbarE_ev,
      dzConformal_const_mul μ (3 / 2 : ℂ) ((hNm_cd.mul hA_cd).sub (hL_cd.conj.mul hE_cd)),
      dzConformal_sub μ (hNm_cd.mul hA_cd) (hL_cd.conj.mul hE_cd),
      dzConformal_mul μ hNm_cd hA_cd,
      dzConformal_mul μ hL_cd.conj hE_cd,
      hB2m, coulombWeylNp_unfold_dzA μ U V a Y lam p, hB4a, hB1z, hB1zb]
    dsimp only [A, C, L, beta, Np, Nm, E] at hB5_p ⊢
    exact bochner_weyl_algebra (Real.exp (2 * a p) : ℂ) (Λ : ℂ)
      (dzConformal μ (fun r => (a r : ℂ)) p) (L p) (starRingEnd ℂ (L p))
      (A p) (C p) (beta p) (Np p) (Nm p) (E p) hB5_p
  -- Expand 4 dz(dbar E) + 6(L̄ dz E + L dbar E) in real coordinates and match div_μ(ρ³ ∇E):
  have hddE := dzConformal_dbarConformal_eq_quarter_laplacian μ
    (hE2.1.contDiffAt hnh) (hE2.2.contDiffAt hnh)
  have hU_d : DifferentiableAt ℝ U p := (hU3.contDiffAt hnh).differentiableAt (by norm_num)
  have hV_d : DifferentiableAt ℝ V p := (hV3.contDiffAt hnh).differentiableAt (by norm_num)
  have hρ3_d : DifferentiableAt ℝ (fun q => (U q * V q) ^ 3) p := (hU_d.fun_mul hV_d).fun_pow 3
  have hEre_dx_d : DifferentiableAt ℝ (dxConformal (fun q => (E q).re)) p :=
    (((contDiffOn_dxConformal (k := 1) hO hE2.1).contDiffAt hnh)).differentiableAt (by decide)
  have hEre_dy_d : DifferentiableAt ℝ (dyConformal (fun q => (E q).re)) p :=
    (((contDiffOn_dyConformal (k := 1) hO hE2.1).contDiffAt hnh)).differentiableAt (by decide)
  have hEim_dx_d : DifferentiableAt ℝ (dxConformal (fun q => (E q).im)) p :=
    (((contDiffOn_dxConformal (k := 1) hO hE2.2).contDiffAt hnh)).differentiableAt (by decide)
  have hEim_dy_d : DifferentiableAt ℝ (dyConformal (fun q => (E q).im)) p :=
    (((contDiffOn_dyConformal (k := 1) hO hE2.2).contDiffAt hnh)).differentiableAt (by decide)
  have hdir_ρ3 (v : OrbitPlane) :
      directional v (fun q => (U q * V q) ^ 3) p =
        3 * (U p * V p) ^ 2 * (directional v U p * V p + U p * directional v V p) := by
    have hcb : (fun q => (U q * V q) ^ 3) = fun q => ((U q * V q) * (U q * V q)) * (U q * V q) := by
      funext q; ring
    have hρ_d := hU_d.fun_mul hV_d
    rw [hcb, directional_mul_real v (hρ_d.fun_mul hρ_d) hρ_d,
      directional_mul_real v hρ_d hρ_d, directional_mul_real v hU_d hV_d]
    ring
  have hL_re_p : (L p).re = (1 / 2) * μ⁻¹ * (dxConformal U p / U p + dxConformal V p / V p) := by
    dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
  have hL_im_p : (L p).im = -(1 / 2) * (dyConformal U p / U p + dyConformal V p / V p) := by
    dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
  have hDivRe :
      weightedDivergence directions (conformalWeights μ)
        (weylBochnerGradRe (fun q => U q * V q) E) p =
      (U p * V p) ^ 3 * Real.exp (2 * a p) *
        (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).re := by
    have hreB := congrArg Complex.re hBochner
    rw [Complex.add_re, hddE] at hreB
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
      dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im,
      hL_re_p, hL_im_p] at hreB
    unfold weightedDivergence conformalWeights weylBochnerGradRe
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul, one_mul]
    change directional (directions 0)
          (fun q => μ⁻¹ ^ 2 * ((U q * V q) ^ 3 * dxConformal (fun r => (E r).re) q)) p +
        directional (directions 1)
          (fun q => (U q * V q) ^ 3 * dyConformal (fun r => (E r).re) q) p = _
    rw [directional_mul_real (directions 0) (differentiableAt_const _) (hρ3_d.fun_mul hEre_dx_d),
      directional_const, zero_mul, zero_add,
      directional_mul_real (directions 0) hρ3_d hEre_dx_d,
      directional_mul_real (directions 1) hρ3_d hEre_dy_d,
      hdir_ρ3 (directions 0), hdir_ρ3 (directions 1)]
    have hUp := hUne p hp
    have hVp := hVne p hp
    unfold conformalLaplacian at hreB
    unfold dxConformal dyConformal at hreB ⊢
    have hmul3 := congrArg (fun t => (U p * V p) ^ 3 * t) hreB
    field_simp [hUp, hVp, hμ] at hmul3 ⊢
    linarith
  have hDivIm :
      weightedDivergence directions (conformalWeights μ)
        (weylBochnerGradIm (fun q => U q * V q) E) p =
      (U p * V p) ^ 3 * Real.exp (2 * a p) *
        (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).im := by
    have himB := congrArg Complex.im hBochner
    rw [Complex.add_im, hddE] at himB
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
      dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im,
      hL_re_p, hL_im_p] at himB
    unfold weightedDivergence conformalWeights weylBochnerGradIm
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul, one_mul]
    change directional (directions 0)
          (fun q => μ⁻¹ ^ 2 * ((U q * V q) ^ 3 * dxConformal (fun r => (E r).im) q)) p +
        directional (directions 1)
          (fun q => (U q * V q) ^ 3 * dyConformal (fun r => (E r).im) q) p = _
    rw [directional_mul_real (directions 0) (differentiableAt_const _) (hρ3_d.fun_mul hEim_dx_d),
      directional_const, zero_mul, zero_add,
      directional_mul_real (directions 0) hρ3_d hEim_dx_d,
      directional_mul_real (directions 1) hρ3_d hEim_dy_d,
      hdir_ρ3 (directions 0), hdir_ρ3 (directions 1)]
    have hUp := hUne p hp
    have hVp := hVne p hp
    unfold conformalLaplacian at himB
    unfold dxConformal dyConformal at himB ⊢
    have hmul3 := congrArg (fun t => (U p * V p) ^ 3 * t) himB
    field_simp [hUp, hVp, hμ] at hmul3 ⊢
    linarith
  exact ⟨⟨hB1z, hB1zb⟩, ⟨hB2p, hB2m⟩, ⟨hL3, hL4⟩, ⟨hEqI, hEqII⟩, ⟨hBochner, hDivRe, hDivIm⟩⟩

/-! ### 3. Elementary Jordan/Exponential Estimates, 2D Corner MVT, and Cotangent Pole Cancellation -/

private theorem jordan_sin_lower_bound {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    (2 / Real.pi) * t ≤ Real.sin t := by
  let f : ℝ → ℝ := fun s => (2 / Real.pi) * s - Real.sin s
  have hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
    ((continuous_const.mul continuous_id).sub Real.continuous_sin).continuousOn
  have hne : (Icc 0 (Real.pi / 2)).Nonempty := ⟨0, le_rfl, (half_pos Real.pi_pos).le⟩
  rcases isCompact_Icc.exists_isMaxOn hne hf_cont with ⟨t₀, ht₀, hmax⟩
  suffices h0 : f t₀ ≤ 0 by
    have hle := (hmax ht).trans h0
    dsimp only [f] at hle
    linarith
  rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
  · dsimp only [f]; simp
  · rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
    · dsimp only [f]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      rw [Real.sin_pi_div_two]
      field_simp [hpi_ne]; norm_num
    · exfalso
      have hfc2 : ContDiffAt ℝ 2 f t₀ :=
        ((contDiff_const.mul contDiff_id).sub Real.contDiff_sin).contDiffAt
      have htest := deriv_zero_and_second_deriv_nonpos_of_interior_max
        hpos hlt hfc2 (fun s hs => hmax hs)
      have hdf1 : deriv f = fun s => (2 / Real.pi) - Real.cos s := by
        funext s
        have hd : HasDerivAt f ((2 / Real.pi) * 1 - Real.cos s) s :=
          HasDerivAt.sub ((hasDerivAt_id s).const_mul (2 / Real.pi)) (Real.hasDerivAt_sin s)
        rw [hd.deriv]; ring
      have hdf2 : deriv (deriv f) t₀ = Real.sin t₀ := by
        rw [hdf1]
        have hd : HasDerivAt (fun s => (2 / Real.pi) - Real.cos s) (0 - -Real.sin t₀) t₀ :=
          HasDerivAt.sub (hasDerivAt_const t₀ (2 / Real.pi)) (Real.hasDerivAt_cos t₀)
        rw [hd.deriv]; ring
      rw [hdf2] at htest
      have hsin_pos : 0 < Real.sin t₀ :=
        Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
      linarith [htest.2]

private theorem dist_edge_le_half_pi_sin {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    (t ≤ Real.pi / 2 → t ≤ (Real.pi / 2) * Real.sin t) ∧
    (Real.pi / 2 ≤ t → Real.pi - t ≤ (Real.pi / 2) * Real.sin t) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · have hj := jordan_sin_lower_bound ⟨ht.1, hle⟩
    have hm := mul_le_mul_of_nonneg_left hj (half_pos hpi_pos).le
    have heq : (Real.pi / 2) * ((2 / Real.pi) * t) = t := by
      field_simp [hpi_pos.ne']
    linarith
  · have hsub : Real.pi - t ∈ Icc 0 (Real.pi / 2) := ⟨by linarith [ht.2], by linarith⟩
    have hj := jordan_sin_lower_bound hsub
    rw [Real.sin_pi_sub] at hj
    have hm := mul_le_mul_of_nonneg_left hj (half_pos hpi_pos).le
    have heq : (Real.pi / 2) * ((2 / Real.pi) * (Real.pi - t)) = Real.pi - t := by
      field_simp [hpi_pos.ne']
    linarith

private theorem abs_exp_sub_one_le (t : ℝ) :
    |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ht]
    have h2 : 1 - Real.exp (-t) ≤ t := by
      linarith [Real.add_one_le_exp (-t)]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
    have hexp : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
    have h2 : 1 - Real.exp t ≤ -t := by
      linarith [Real.add_one_le_exp t]
    have habs_neg : |Real.exp t - 1| = 1 - Real.exp t := by
      rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr h1)]
    rw [habs_neg, abs_of_nonpos ht]
    have he_ge : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht)
    nlinarith

private theorem abs_exp_sub_one_sub_le (t : ℝ) :
    |Real.exp t - 1 - t| ≤ Real.exp |t| * t ^ 2 := by
  have hnn : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
  rw [abs_of_nonneg hnn]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    let g : ℝ → ℝ := fun s => s ^ 2 - (1 - Real.exp (-s) - s * Real.exp (-s))
    have hg_diff : ∀ s, HasDerivAt g (2 * s - s * Real.exp (-s)) s := by
      intro s
      have hens : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-s)) s := by
        have h0 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-s) * -1) s :=
          (hasDerivAt_neg s).exp
        exact h0.congr_deriv (by ring)
      have hsens : HasDerivAt (fun u => u * Real.exp (-u))
          (1 * Real.exp (-s) + s * (-Real.exp (-s))) s :=
        (hasDerivAt_id s).mul hens
      have hs2 : HasDerivAt (fun u => u ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by ring)
      have hinner : HasDerivAt (fun u => 1 - Real.exp (-u) - u * Real.exp (-u))
          (s * Real.exp (-s)) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub hens).sub hsens).congr_deriv (by ring)
      exact hs2.sub hinner
    have hg_mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun s _ => (hg_diff s).continuousAt.continuousWithinAt
      · exact fun s _ => (hg_diff s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hg_diff s).deriv]
        have he_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hs])
        nlinarith [mem_Ioi.mp hs]
    have hg0 : g 0 ≤ g t := hg_mono (mem_Ici.mpr le_rfl) ht ht
    have hg0_val : g 0 = 0 := by dsimp [g]; simp
    rw [hg0_val] at hg0
    dsimp only [g] at hg0
    have h1 : 1 - Real.exp (-t) - t * Real.exp (-t) ≤ t ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    have hexp : Real.exp t * (1 - Real.exp (-t) - t * Real.exp (-t)) =
        Real.exp t - 1 - t := by
      have h0 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp t * (1 - Real.exp (-t) - t * Real.exp (-t))
            = Real.exp t - Real.exp t * Real.exp (-t) -
                t * (Real.exp t * Real.exp (-t)) := by ring
        _ = Real.exp t - 1 - t := by rw [h0]; ring
    linarith
  · rw [abs_of_nonpos ht]
    let s₀ : ℝ := -t
    have hs₀ : 0 ≤ s₀ := neg_nonneg.mpr ht
    let k : ℝ → ℝ := fun s => s ^ 2 - (Real.exp (-s) - 1 + s)
    have hk_diff : ∀ s, HasDerivAt k (2 * s - (-Real.exp (-s) + 1)) s := by
      intro s
      have hens : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-s)) s :=
        ((hasDerivAt_neg s).exp).congr_deriv (by ring)
      have hs2 : HasDerivAt (fun u => u ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by ring)
      have hinner : HasDerivAt (fun u => Real.exp (-u) - 1 + u) (-Real.exp (-s) + 1) s :=
        ((hens.sub (hasDerivAt_const s (1 : ℝ))).add (hasDerivAt_id s)).congr_deriv (by ring)
      exact hs2.sub hinner
    have hk_mono : MonotoneOn k (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun s _ => (hk_diff s).continuousAt.continuousWithinAt
      · exact fun s _ => (hk_diff s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hk_diff s).deriv]
        have hadd := Real.add_one_le_exp (-s)
        have hs_pos : 0 < s := mem_Ioi.mp hs
        linarith
    have hk0 : k 0 ≤ k s₀ := hk_mono (mem_Ici.mpr le_rfl) hs₀ hs₀
    have hk0_val : k 0 = 0 := by dsimp [k]; simp
    rw [hk0_val] at hk0
    dsimp only [k, s₀] at hk0
    have h1 : Real.exp t - 1 - t ≤ t ^ 2 := by
      simp only [neg_neg, neg_sq] at hk0
      linarith
    have he_ge : 1 ≤ Real.exp (-t) := Real.one_le_exp hs₀
    nlinarith [sq_nonneg t]

private theorem abs_exp_sub_one_sub_mul_exp_le (t : ℝ) :
    |Real.exp t - 1 - t * Real.exp t| ≤ Real.exp (2 * |t|) * t ^ 2 := by
  have hid : Real.exp t - 1 - t * Real.exp t =
      -Real.exp t * (Real.exp (-t) - 1 - (-t)) := by
    have h0 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp t - 1 - t * Real.exp t
          = Real.exp t - Real.exp t * Real.exp (-t) - t * Real.exp t := by rw [h0]
      _ = -Real.exp t * (Real.exp (-t) - 1 - (-t)) := by ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (Real.exp_pos t)]
  have hb := abs_exp_sub_one_sub_le (-t)
  rw [abs_neg, neg_sq] at hb
  have hexp_le : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  calc
    Real.exp t * |Real.exp (-t) - 1 - -t|
        ≤ Real.exp |t| * (Real.exp |t| * t ^ 2) :=
          mul_le_mul hexp_le hb (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * |t|) * t ^ 2 := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf

private theorem abs_sub_le_of_hasDerivAt_le
    {a b M : ℝ} (hab : a ≤ b)
    {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hbd : ∀ t ∈ Ioo a b, |g' t| ≤ M) :
    |g b - g a| ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rcases exists_hasDerivAt_eq_slope g g' hlt hcont hderiv with ⟨c, hc, hceq⟩
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have heq : g b - g a = g' c * (b - a) := ((eq_div_iff hpos.ne').mp hceq).symm
    rw [heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbd c hc) hpos.le

/-- **2D MVT + Jordan Edge-and-Corner Decay Lemma**:
Every `C²` function `f` on an open neighborhood `Ω' ⊇ [0, π]²` that vanishes on all four sides
`x ∈ {0, π}` and `y ∈ {0, π}` satisfies `|f(x, y)| ≤ C · (sin x · sin y)` on all of `[0, π]²`. -/
theorem abs_le_const_mul_sin_mul_sin_of_vanish_boundary
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {f : OrbitPlane → ℝ} (hf2 : ContDiffOn ℝ 2 f Ω')
    (hX0 : ∀ y ∈ Icc 0 Real.pi, f (0, y) = 0 ∧ f (Real.pi, y) = 0)
    (hY0 : ∀ x ∈ Icc 0 Real.pi, f (x, 0) = 0 ∧ f (x, Real.pi) = 0) :
    ∃ C ≥ 0, ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
      |f p| ≤ C * (Real.sin p.1 * Real.sin p.2) := by
  let D := orbitRect 0 Real.pi 0 Real.pi
  have hD_comp : IsCompact D := orbitRect_isCompact 0 Real.pi 0 Real.pi
  have hD_ne : D.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩⟩
  have hf1 : ContDiffOn ℝ 1 f Ω' := hf2.of_le (by norm_num)
  have hfx1 : ContDiffOn ℝ 1 (dxConformal f) Ω' := contDiffOn_dxConformal (k := 1) hO hf2
  have hfxy0 : ContinuousOn (dyConformal (dxConformal f)) D :=
    (contDiffOn_dyConformal (k := 0) hO hfx1).continuousOn.mono hSub
  rcases hD_comp.exists_isMaxOn hD_ne (continuous_abs.comp_continuousOn hfxy0) with
    ⟨qₘ, hqₘD, hqₘMax⟩
  let M : ℝ := |dyConformal (dxConformal f) qₘ|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hM_bd : ∀ q ∈ D, |dyConformal (dxConformal f) q| ≤ M := fun q hq => hqₘMax hq
  -- First show dxConformal f (x, 0) = 0 and dxConformal f (x, π) = 0 for all x ∈ Icc 0 π:
  have hfx_y0 : ∀ x ∈ Icc 0 Real.pi,
      dxConformal f (x, 0) = 0 ∧ dxConformal f (x, Real.pi) = 0 := by
    have hfx_c0 : ContinuousOn (fun x => dxConformal f (x, 0)) (Icc 0 Real.pi) :=
      (hfx1.continuousOn.mono hSub).comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, ⟨le_rfl, Real.pi_pos.le⟩⟩)
    have hfx_cpi : ContinuousOn (fun x => dxConformal f (x, Real.pi)) (Icc 0 Real.pi) :=
      (hfx1.continuousOn.mono hSub).comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, ⟨Real.pi_pos.le, le_rfl⟩⟩)
    have h_ioo : ∀ x ∈ Ioo 0 Real.pi,
        dxConformal f (x, 0) = 0 ∧ dxConformal f (x, Real.pi) = 0 := by
      intro x hx
      have hd0 := hasDerivAt_slice_first
        ((hf1.contDiffAt (hO.mem_nhds (hSub ⟨Ioo_subset_Icc_self hx, ⟨le_rfl, Real.pi_pos.le⟩⟩))).differentiableAt
          (by decide))
      have hdpi := hasDerivAt_slice_first
        ((hf1.contDiffAt (hO.mem_nhds (hSub ⟨Ioo_subset_Icc_self hx, ⟨Real.pi_pos.le, le_rfl⟩⟩))).differentiableAt
          (by decide))
      have hev0 : (fun t => f (t, 0)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using (hY0 t (Ioo_subset_Icc_self ht)).1
      have hevpi : (fun t => f (t, Real.pi)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using (hY0 t (Ioo_subset_Icc_self ht)).2
      exact ⟨(hd0.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const x 0),
             (hdpi.congr_of_eventuallyEq hevpi.symm).unique (hasDerivAt_const x 0)⟩
    have heq0 : EqOn (fun x => dxConformal f (x, 0)) (fun _ => (0 : ℝ)) (Icc 0 Real.pi) :=
      Set.EqOn.of_subset_closure (fun x hx => (h_ioo x hx).1)
        hfx_c0 continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo Real.pi_pos.ne])
    have heqpi : EqOn (fun x => dxConformal f (x, Real.pi)) (fun _ => (0 : ℝ)) (Icc 0 Real.pi) :=
      Set.EqOn.of_subset_closure (fun x hx => (h_ioo x hx).2)
        hfx_cpi continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo Real.pi_pos.ne])
    exact fun x hx => ⟨heq0 hx, heqpi hx⟩
  -- Step 1: Bound |dxConformal f (x, y)| ≤ M * (π / 2) * sin y for all (x, y) ∈ D:
  have hfx_bd : ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi,
      |dxConformal f (x, y)| ≤ M * (Real.pi / 2) * Real.sin y := by
    intro x hx y hy
    rcases le_total y (Real.pi / 2) with hyle | hyge
    · have hc : ContinuousOn (fun s => dxConformal f (x, s)) (Icc 0 y) :=
        (hfx1.continuousOn.mono hSub).comp (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨hx, ⟨hs.1, hs.2.trans hy.2⟩⟩)
      have hd : ∀ s ∈ Ioo 0 y,
          HasDerivAt (fun u => dxConformal f (x, u)) (dyConformal (dxConformal f) (x, s)) s :=
        fun s hs => hasDerivAt_slice_second
          ((hfx1.contDiffAt (hO.mem_nhds (hSub ⟨hx, ⟨hs.1.le, hs.2.le.trans hy.2⟩⟩))).differentiableAt
            (by decide))
      have hmvt := abs_sub_le_of_hasDerivAt_le hy.1 hc hd
        (fun s hs => hM_bd (x, s) ⟨hx, ⟨hs.1.le, hs.2.le.trans hy.2⟩⟩)
      rw [(hfx_y0 x hx).1, sub_zero, sub_zero] at hmvt
      have hj := (dist_edge_le_half_pi_sin hy).1 hyle
      calc
        |dxConformal f (x, y)| ≤ M * y := hmvt
        _ ≤ M * ((Real.pi / 2) * Real.sin y) := mul_le_mul_of_nonneg_left hj hM_nn
        _ = M * (Real.pi / 2) * Real.sin y := by ring
    · have hc : ContinuousOn (fun s => dxConformal f (x, s)) (Icc y Real.pi) :=
        (hfx1.continuousOn.mono hSub).comp (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨hx, ⟨hy.1.trans hs.1, hs.2⟩⟩)
      have hd : ∀ s ∈ Ioo y Real.pi,
          HasDerivAt (fun u => dxConformal f (x, u)) (dyConformal (dxConformal f) (x, s)) s :=
        fun s hs => hasDerivAt_slice_second
          ((hfx1.contDiffAt (hO.mem_nhds (hSub ⟨hx, ⟨hy.1.trans hs.1.le, hs.2.le⟩⟩))).differentiableAt
            (by decide))
      have hmvt := abs_sub_le_of_hasDerivAt_le hy.2 hc hd
        (fun s hs => hM_bd (x, s) ⟨hx, ⟨hy.1.trans hs.1.le, hs.2.le⟩⟩)
      rw [(hfx_y0 x hx).2, zero_sub, abs_neg] at hmvt
      have hj := (dist_edge_le_half_pi_sin hy).2 hyge
      calc
        |dxConformal f (x, y)| ≤ M * (Real.pi - y) := hmvt
        _ ≤ M * ((Real.pi / 2) * Real.sin y) := mul_le_mul_of_nonneg_left hj hM_nn
        _ = M * (Real.pi / 2) * Real.sin y := by ring
  -- Step 2: Bound |f (x, y)| ≤ (M * (π / 2) ^ 2) * (sin x * sin y) for all (x, y) ∈ D:
  refine ⟨M * (Real.pi / 2) ^ 2, by positivity, fun p hp => ?_⟩
  have hsiny_nn : 0 ≤ Real.sin p.2 := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  have hMy_nn : 0 ≤ M * (Real.pi / 2) * Real.sin p.2 := by positivity
  rcases le_total p.1 (Real.pi / 2) with hxle | hxge
  · have hc : ContinuousOn (fun t => f (t, p.2)) (Icc 0 p.1) :=
      (hf1.continuousOn.mono hSub).comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩)
    have hd : ∀ t ∈ Ioo 0 p.1,
        HasDerivAt (fun u => f (u, p.2)) (dxConformal f (t, p.2)) t :=
      fun t ht => hasDerivAt_slice_first
        ((hf1.contDiffAt (hO.mem_nhds (@hSub (t, p.2) ⟨⟨ht.1.le, ht.2.le.trans hp.1.2⟩, hp.2⟩))).differentiableAt
          (by decide))
    have hmvt := abs_sub_le_of_hasDerivAt_le hp.1.1 hc hd
      (fun t ht => hfx_bd t ⟨ht.1.le, ht.2.le.trans hp.1.2⟩ p.2 hp.2)
    rw [(hX0 p.2 hp.2).1, sub_zero, sub_zero, Prod.mk.eta] at hmvt
    have hj := (dist_edge_le_half_pi_sin hp.1).1 hxle
    calc
      |f p| ≤ (M * (Real.pi / 2) * Real.sin p.2) * p.1 := hmvt
      _ ≤ (M * (Real.pi / 2) * Real.sin p.2) * ((Real.pi / 2) * Real.sin p.1) :=
          mul_le_mul_of_nonneg_left hj hMy_nn
      _ = M * (Real.pi / 2) ^ 2 * (Real.sin p.1 * Real.sin p.2) := by ring
  · have hc : ContinuousOn (fun t => f (t, p.2)) (Icc p.1 Real.pi) :=
      (hf1.continuousOn.mono hSub).comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨⟨hp.1.1.trans ht.1, ht.2⟩, hp.2⟩)
    have hd : ∀ t ∈ Ioo p.1 Real.pi,
        HasDerivAt (fun u => f (u, p.2)) (dxConformal f (t, p.2)) t :=
      fun t ht => hasDerivAt_slice_first
        ((hf1.contDiffAt (hO.mem_nhds (@hSub (t, p.2) ⟨⟨hp.1.1.trans ht.1.le, ht.2.le⟩, hp.2⟩))).differentiableAt
          (by decide))
    have hmvt := abs_sub_le_of_hasDerivAt_le hp.1.2 hc hd
      (fun t ht => hfx_bd t ⟨hp.1.1.trans ht.1.le, ht.2.le⟩ p.2 hp.2)
    rw [(hX0 p.2 hp.2).2, zero_sub, abs_neg, Prod.mk.eta] at hmvt
    have hj := (dist_edge_le_half_pi_sin hp.1).2 hxge
    calc
      |f p| ≤ (M * (Real.pi / 2) * Real.sin p.2) * (Real.pi - p.1) := hmvt
      _ ≤ (M * (Real.pi / 2) * Real.sin p.2) * ((Real.pi / 2) * Real.sin p.1) :=
          mul_le_mul_of_nonneg_left hj hMy_nn
      _ = M * (Real.pi / 2) ^ 2 * (Real.sin p.1 * Real.sin p.2) := by ring

/-! ### 4. Cotangent Pole Cancellation, Automatic Boundary-Flux Vanishing, and End-to-End Two-Horizon Petrov Type-D Uniqueness -/

set_option backward.isDefEq.respectTransparency true

private theorem exists_nonneg_bound_on_orbitRect
    {g : OrbitPlane → ℝ} (hg : ContinuousOn g (orbitRect 0 Real.pi 0 Real.pi)) :
    ∃ M ≥ 0, ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, |g p| ≤ M := by
  have hD_comp : IsCompact (orbitRect 0 Real.pi 0 Real.pi) :=
    orbitRect_isCompact 0 Real.pi 0 Real.pi
  have hD_ne : (orbitRect 0 Real.pi 0 Real.pi).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩⟩
  rcases hD_comp.exists_isMaxOn hD_ne (continuous_abs.comp_continuousOn hg) with ⟨q, _, hq⟩
  exact ⟨|g q|, abs_nonneg _, fun p hp => hq hp⟩

private theorem exists_grad_bound_on_orbitRect
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω') (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {g : OrbitPlane → ℝ} (hg : ContDiffOn ℝ 1 g Ω') :
    ∃ M ≥ 0, ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
      |dxConformal g p| ≤ M ∧ |dyConformal g p| ≤ M := by
  rcases exists_nonneg_bound_on_orbitRect
    ((contDiffOn_dxConformal (k := 0) hO hg).continuousOn.mono hSub) with ⟨M₁, hM₁_nn, hM₁⟩
  rcases exists_nonneg_bound_on_orbitRect
    ((contDiffOn_dyConformal (k := 0) hO hg).continuousOn.mono hSub) with ⟨M₂, hM₂_nn, hM₂⟩
  exact ⟨M₁ + M₂, by positivity, fun p hp =>
    ⟨(hM₁ p hp).trans (by linarith), (hM₂ p hp).trans (by linarith)⟩⟩

private theorem dx_dy_sin_fst (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.1) p = Real.cos p.1 ∧
    dyConformal (fun q : OrbitPlane => Real.sin q.1) p = 0 ∧
    dxConformal (fun q : OrbitPlane => Real.cos q.1) p = -Real.sin p.1 ∧
    dyConformal (fun q : OrbitPlane => Real.cos q.1) p = 0 := by
  have hs : HasFDerivAt (fun q : OrbitPlane => Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun q : OrbitPlane => Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal dyConformal directional
  rw [hs.fderiv, hc.fderiv]
  simp [directions, Prolate.radial, Prolate.polar]

private theorem dx_dy_sin_snd (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.2) p = 0 ∧
    dyConformal (fun q : OrbitPlane => Real.sin q.2) p = Real.cos p.2 ∧
    dxConformal (fun q : OrbitPlane => Real.cos q.2) p = 0 ∧
    dyConformal (fun q : OrbitPlane => Real.cos q.2) p = -Real.sin p.2 := by
  have hs : HasFDerivAt (fun q : OrbitPlane => Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun q : OrbitPlane => Real.cos q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal dyConformal directional
  rw [hs.fderiv, hc.fderiv]
  simp [directions, Prolate.radial, Prolate.polar]

private def coulombCotTermX (s : ℝ) (lam₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) * Real.cos p.1 /
    (2 * Real.sin p.1)

private def coulombCotCancelX (s : ℝ) (lam₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -(s / 2) * dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p +
    coulombCotTermX s lam₀ p

private def coulombCotCancelY (s : ℝ) (lam₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -(s / 2) * dyConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p +
    (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) * Real.cos p.2 /
      (2 * Real.sin p.2)

private theorem coulombCotTermX_dx_dy_eq
    (s : ℝ) {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω')
    {p : OrbitPlane} (hpΩ : p ∈ Ω') (hsin1 : Real.sin p.1 ≠ 0) :
    let lam : OrbitPlane → ℝ := fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q
    DifferentiableAt ℝ (coulombCotTermX s lam₀) p ∧
    dxConformal (coulombCotTermX s lam₀) p =
      -(Real.exp (s * lam p) - 1 - (s * lam p) * Real.exp (s * lam p)) /
          (2 * (Real.sin p.1) ^ 2) +
        (1 / 2) * Real.exp (s * lam p) *
          (-(s * lam p) + s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p) ∧
    dyConformal (coulombCotTermX s lam₀) p =
      (s / 2) * Real.exp (s * lam p) * Real.cos p.1 *
        (Real.cos p.2 * lam₀ p + Real.sin p.2 * dyConformal lam₀ p) := by
  dsimp only
  have h1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) p :=
    (Real.differentiable_sin.comp differentiable_fst) p
  have h2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) p :=
    (Real.differentiable_sin.comp differentiable_snd) p
  have h3 : DifferentiableAt ℝ lam₀ p :=
    (hlam₀.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hlam_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) p :=
    (h1.fun_mul h2).fun_mul h3
  have hdxlam : dxConformal (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) p =
      Real.cos p.1 * Real.sin p.2 * lam₀ p +
        Real.sin p.1 * Real.sin p.2 * dxConformal lam₀ p := by
    have hs1 := (dx_dy_sin_fst p).1
    have hs2 := (dx_dy_sin_snd p).1
    unfold dxConformal at hs1 hs2 ⊢
    rw [directional_mul_real (directions 0) (h1.fun_mul h2) h3,
      directional_mul_real (directions 0) h1 h2, hs1, hs2]
    ring
  have hdylam : dyConformal (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) p =
      Real.sin p.1 * Real.cos p.2 * lam₀ p +
        Real.sin p.1 * Real.sin p.2 * dyConformal lam₀ p := by
    have hs1 := (dx_dy_sin_fst p).2.1
    have hs2 := (dx_dy_sin_snd p).2.1
    unfold dyConformal at hs1 hs2 ⊢
    rw [directional_mul_real (directions 1) (h1.fun_mul h2) h3,
      directional_mul_real (directions 1) h1 h2, hs1, hs2]
    ring
  have hslam_d : DifferentiableAt ℝ
      (fun q : OrbitPlane => s * (Real.sin q.1 * Real.sin q.2 * lam₀ q)) p :=
    (differentiableAt_const s).fun_mul hlam_d
  have hexps_d : DifferentiableAt ℝ
      (fun q : OrbitPlane => Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q))) p :=
    (Real.differentiable_exp.differentiableAt).comp p hslam_d
  have hcos1_d : DifferentiableAt ℝ (fun q : OrbitPlane => Real.cos q.1) p :=
    (Real.differentiable_cos.comp differentiable_fst) p
  have hnum_d : DifferentiableAt ℝ
      (fun q : OrbitPlane =>
        (Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q)) - 1) * Real.cos q.1) p :=
    (hexps_d.fun_sub (differentiableAt_const 1)).fun_mul hcos1_d
  have hden_d : DifferentiableAt ℝ (fun q : OrbitPlane => 2 * Real.sin q.1) p :=
    (differentiableAt_const 2).fun_mul h1
  have hden_ne : 2 * Real.sin p.1 ≠ 0 := mul_ne_zero two_ne_zero hsin1
  have hterm_d : DifferentiableAt ℝ (coulombCotTermX s lam₀) p := by
    unfold coulombCotTermX
    simp_rw [div_eq_mul_inv]
    exact hnum_d.fun_mul ((hasDerivAt_inv hden_ne).comp_hasFDerivAt p hden_d.hasFDerivAt).differentiableAt
  have hdir_div_p (v : OrbitPlane) :
      directional v (coulombCotTermX s lam₀) p =
        (directional v (fun q =>
            (Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q)) - 1) * Real.cos q.1) p *
              (2 * Real.sin p.1) -
          ((Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) * Real.cos p.1) *
            directional v (fun q => 2 * Real.sin q.1) p) / (2 * Real.sin p.1) ^ 2 := by
    unfold coulombCotTermX
    have hi : HasFDerivAt (fun q : OrbitPlane => (2 * Real.sin q.1)⁻¹)
        ((-((2 * Real.sin p.1) ^ 2)⁻¹) • fderiv ℝ (fun q : OrbitPlane => 2 * Real.sin q.1) p) p :=
      (hasDerivAt_inv hden_ne).comp_hasFDerivAt p hden_d.hasFDerivAt
    have hei : directional v (fun q : OrbitPlane => (2 * Real.sin q.1)⁻¹) p =
        (-((2 * Real.sin p.1) ^ 2)⁻¹) * directional v (fun q : OrbitPlane => 2 * Real.sin q.1) p := by
      unfold directional; rw [hi.fderiv]; rfl
    simp_rw [div_eq_mul_inv]
    rw [directional_mul_real v hnum_d hi.differentiableAt, hei]
    field_simp [hden_ne]; ring
  have hdir_exps (v : OrbitPlane) :
      directional v (fun q => Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q))) p =
        Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) *
          (s * directional v (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p) := by
    have he := hslam_d.hasFDerivAt.exp
    have hl : directional v (fun q => Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q))) p =
        Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) *
          directional v (fun q => s * (Real.sin q.1 * Real.sin q.2 * lam₀ q)) p := by
      unfold directional; rw [he.fderiv]; rfl
    rw [hl, directional_mul_real v (differentiableAt_const s) hlam_d,
      directional_const, zero_mul, zero_add]
  refine ⟨hterm_d, ?_, ?_⟩
  · change directional (directions 0) (coulombCotTermX s lam₀) p = _
    rw [hdir_div_p (directions 0),
      directional_mul_real (directions 0)
        (hexps_d.fun_sub (differentiableAt_const 1)) hcos1_d,
      directional_sub_real (directions 0) hexps_d (differentiableAt_const 1),
      directional_const, sub_zero,
      hdir_exps (directions 0),
      directional_mul_real (directions 0) (differentiableAt_const 2) h1,
      directional_const, zero_mul, zero_add]
    change ((Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) *
        (s * dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p) * Real.cos p.1 +
        (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) *
          dxConformal (fun q : OrbitPlane => Real.cos q.1) p) *
          (2 * Real.sin p.1) -
        (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) * Real.cos p.1 *
          (2 * dxConformal (fun q : OrbitPlane => Real.sin q.1) p)) /
          (2 * Real.sin p.1) ^ 2 = _
    rw [(dx_dy_sin_fst p).1, (dx_dy_sin_fst p).2.2.1, hdxlam]
    set ex := Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p))
    have hcos_sq : (Real.cos p.1) ^ 2 = 1 - (Real.sin p.1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq p.1]
    field_simp [hsin1]
    linear_combination -(ex - 1 - s * (Real.sin p.1 * Real.sin p.2 * lam₀ p) * ex) * hcos_sq
  · change directional (directions 1) (coulombCotTermX s lam₀) p = _
    rw [hdir_div_p (directions 1),
      directional_mul_real (directions 1)
        (hexps_d.fun_sub (differentiableAt_const 1)) hcos1_d,
      directional_sub_real (directions 1) hexps_d (differentiableAt_const 1),
      directional_const, sub_zero,
      hdir_exps (directions 1),
      directional_mul_real (directions 1) (differentiableAt_const 2) h1,
      directional_const, zero_mul, zero_add]
    change ((Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) *
        (s * dyConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p) * Real.cos p.1 +
        (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) *
          dyConformal (fun q : OrbitPlane => Real.cos q.1) p) *
          (2 * Real.sin p.1) -
        (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * lam₀ p)) - 1) * Real.cos p.1 *
          (2 * dyConformal (fun q : OrbitPlane => Real.sin q.1) p)) /
          (2 * Real.sin p.1) ^ 2 = _
    rw [(dx_dy_sin_fst p).2.1, (dx_dy_sin_fst p).2.2.2, hdylam]
    field_simp [hsin1]
    ring

private theorem coulombCotCancelX_val_bound
    {s : ℝ} (hs : s ^ 2 = 1)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∃ C_val ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |coulombCotCancelX s lam₀ p| ≤ C_val * (Real.sin p.1 * Real.sin p.2) := by
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs]; norm_num
    nlinarith [abs_nonneg s]
  have hlam2 : ContDiffOn ℝ 2 (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q) Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀
  have hdxlam_eq : ∀ q ∈ Ω',
      dxConformal (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) q =
        Real.cos q.1 * Real.sin q.2 * lam₀ q +
          Real.sin q.1 * Real.sin q.2 * dxConformal lam₀ q := by
    intro q hq
    have h1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
      (Real.differentiable_sin.comp differentiable_fst) q
    have h2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
      (Real.differentiable_sin.comp differentiable_snd) q
    have h3 : DifferentiableAt ℝ lam₀ q :=
      (hlam₀.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
    have hs1 := (dx_dy_sin_fst q).1
    have hs2 := (dx_dy_sin_snd q).1
    unfold dxConformal at hs1 hs2 ⊢
    rw [directional_mul_real (directions 0) (h1.fun_mul h2) h3,
      directional_mul_real (directions 0) h1 h2, hs1, hs2]
    ring
  rcases exists_nonneg_bound_on_orbitRect (hlam2.continuousOn.mono hSub) with ⟨M_lam, _, hMlam⟩
  rcases exists_nonneg_bound_on_orbitRect (hlam₀.continuousOn.mono hSub) with ⟨M_0, hM0_nn, hM0⟩
  rcases exists_nonneg_bound_on_orbitRect
    ((contDiffOn_dxConformal (k := 0) hO (hlam₀.of_le (by norm_num))).continuousOn.mono hSub) with
    ⟨M_x0, hMx0_nn, hMx0⟩
  refine ⟨(1 / 2) * M_x0 + (1 / 2) * Real.exp M_lam * M_0 ^ 2, by positivity, fun p hp => ?_⟩
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hpΩ : p ∈ Ω' := hSub hpD
  have hsin1_pos : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
  have hsin2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hsin2_le : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
  have hcos1_abs : |Real.cos p.1| ≤ 1 := Real.abs_cos_le_one p.1
  obtain ⟨lam_p, hlamp_def⟩ : ∃ x : ℝ, x = Real.sin p.1 * Real.sin p.2 * lam₀ p := ⟨_, rfl⟩
  have hlamp_bd : |lam_p| ≤ M_lam := by rw [hlamp_def]; exact hMlam p hpD
  have habs_slam : |s * lam_p| = |lam_p| := by rw [abs_mul, habs_s, one_mul]
  have hsq_slam : (s * lam_p) ^ 2 = lam_p ^ 2 := by
    calc (s * lam_p) ^ 2 = s ^ 2 * lam_p ^ 2 := by ring
      _ = lam_p ^ 2 := by rw [hs, one_mul]
  have hexp_le1 : Real.exp |lam_p| ≤ Real.exp M_lam := Real.exp_le_exp.mpr hlamp_bd
  have h0sq : (lam₀ p) ^ 2 ≤ M_0 ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hM0_nn]; exact hM0 p hpD)
  have hsplit : coulombCotCancelX s lam₀ p =
      -(s / 2) * (Real.sin p.1 * Real.sin p.2 * dxConformal lam₀ p) +
        (Real.exp (s * lam_p) - 1 - s * lam_p) * Real.cos p.1 / (2 * Real.sin p.1) := by
    unfold coulombCotCancelX coulombCotTermX
    rw [hdxlam_eq p hpΩ, ← hlamp_def, hlamp_def]
    field_simp [hsin1_pos.ne']
    ring
  rw [hsplit]
  have ht1 : |-(s / 2) * (Real.sin p.1 * Real.sin p.2 * dxConformal lam₀ p)| ≤
      (1 / 2) * M_x0 * (Real.sin p.1 * Real.sin p.2) := by
    rw [abs_mul, abs_neg, abs_div, habs_s, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_pos (mul_pos hsin1_pos hsin2_pos)]
    nlinarith [hMx0 p hpD, mul_pos hsin1_pos hsin2_pos]
  have ht2 : |(Real.exp (s * lam_p) - 1 - s * lam_p) * Real.cos p.1 / (2 * Real.sin p.1)| ≤
      (1 / 2) * Real.exp M_lam * M_0 ^ 2 * (Real.sin p.1 * Real.sin p.2) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin1_pos),
      div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hsin1_pos)]
    have hrem := abs_exp_sub_one_sub_le (s * lam_p)
    rw [habs_slam, hsq_slam] at hrem
    have h2 : lam_p ^ 2 ≤ (Real.sin p.1) ^ 2 * Real.sin p.2 * M_0 ^ 2 := by
      rw [hlamp_def]
      have hs2_sq : (Real.sin p.2) ^ 2 ≤ Real.sin p.2 := by nlinarith
      have hprod : (Real.sin p.1 * Real.sin p.2 * lam₀ p) ^ 2 =
          (Real.sin p.1) ^ 2 * ((Real.sin p.2) ^ 2 * (lam₀ p) ^ 2) := by ring
      rw [hprod]
      have hm : (Real.sin p.2) ^ 2 * (lam₀ p) ^ 2 ≤ Real.sin p.2 * M_0 ^ 2 :=
        mul_le_mul hs2_sq h0sq (sq_nonneg _) hsin2_pos.le
      have h3 := mul_le_mul_of_nonneg_left hm (sq_nonneg (Real.sin p.1))
      linarith
    have h3 : Real.exp |lam_p| * lam_p ^ 2 ≤
        Real.exp M_lam * ((Real.sin p.1) ^ 2 * Real.sin p.2 * M_0 ^ 2) :=
      mul_le_mul hexp_le1 h2 (sq_nonneg _) (Real.exp_pos _).le
    have h1 : |Real.exp (s * lam_p) - 1 - s * lam_p| * |Real.cos p.1| ≤
        |Real.exp (s * lam_p) - 1 - s * lam_p| * 1 :=
      mul_le_mul_of_nonneg_left hcos1_abs (abs_nonneg _)
    nlinarith
  have htri := abs_add_le
    (-(s / 2) * (Real.sin p.1 * Real.sin p.2 * dxConformal lam₀ p))
    ((Real.exp (s * lam_p) - 1 - s * lam_p) * Real.cos p.1 / (2 * Real.sin p.1))
  linarith

private theorem coulombCotCancelX_dx_bound
    {s : ℝ} (hs : s ^ 2 = 1)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∃ C_dx ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |dxConformal (coulombCotCancelX s lam₀) p| ≤ C_dx := by
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs]; norm_num
    nlinarith [abs_nonneg s]
  have hlam2 : ContDiffOn ℝ 2 (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q) Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀
  have hdxlam1 : ContDiffOn ℝ 1
      (dxConformal (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q)) Ω' :=
    contDiffOn_dxConformal (k := 1) hO hlam2
  rcases exists_nonneg_bound_on_orbitRect (hlam2.continuousOn.mono hSub) with ⟨M_lam, hMlam_nn, hMlam⟩
  rcases exists_nonneg_bound_on_orbitRect (hlam₀.continuousOn.mono hSub) with ⟨M_0, hM0_nn, hM0⟩
  rcases exists_nonneg_bound_on_orbitRect
    ((contDiffOn_dxConformal (k := 0) hO (hlam₀.of_le (by norm_num))).continuousOn.mono hSub) with
    ⟨M_x0, hMx0_nn, hMx0⟩
  rcases exists_grad_bound_on_orbitRect hO hSub hdxlam1 with ⟨M_gxlam, hMgxlam_nn, hMgxlam⟩
  refine ⟨(1 / 2) * M_gxlam + (1 / 2) * Real.exp (2 * M_lam) * M_0 ^ 2 +
      (1 / 2) * Real.exp M_lam * (M_lam + M_x0), by positivity, fun p hp => ?_⟩
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hpΩ : p ∈ Ω' := hSub hpD
  have hsin1_pos : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
  have hsin2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hsin2_le : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
  have hcos1_abs : |Real.cos p.1| ≤ 1 := Real.abs_cos_le_one p.1
  obtain ⟨lam_p, hlamp_def⟩ : ∃ x : ℝ, x = Real.sin p.1 * Real.sin p.2 * lam₀ p := ⟨_, rfl⟩
  have hlamp_bd : |lam_p| ≤ M_lam := by rw [hlamp_def]; exact hMlam p hpD
  have habs_slam : |s * lam_p| = |lam_p| := by rw [abs_mul, habs_s, one_mul]
  have hsq_slam : (s * lam_p) ^ 2 = lam_p ^ 2 := by
    calc (s * lam_p) ^ 2 = s ^ 2 * lam_p ^ 2 := by ring
      _ = lam_p ^ 2 := by rw [hs, one_mul]
  have hexp_le2 : Real.exp (2 * |lam_p|) ≤ Real.exp (2 * M_lam) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_s_le : Real.exp (s * lam_p) ≤ Real.exp M_lam :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [habs_slam]; exact hlamp_bd))
  have h0sq : (lam₀ p) ^ 2 ≤ M_0 ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hM0_nn]; exact hM0 p hpD)
  rcases coulombCotTermX_dx_dy_eq s hO hlam₀ hpΩ hsin1_pos.ne' with ⟨hterm_d, hterm_dx, _⟩
  dsimp only at hterm_dx
  rw [← hlamp_def] at hterm_dx
  have hdxlam_d : DifferentiableAt ℝ
      (directional (directions 0) (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p :=
    (hdxlam1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hsplit : dxConformal (coulombCotCancelX s lam₀) p =
      -(s / 2) * dxConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p +
        dxConformal (coulombCotTermX s lam₀) p := by
    unfold coulombCotCancelX dxConformal
    rw [directional_add_real (directions 0)
      ((differentiableAt_const (-(s / 2))).fun_mul hdxlam_d) hterm_d,
      directional_mul_real (directions 0) (differentiableAt_const (-(s / 2))) hdxlam_d,
      directional_const, zero_mul, zero_add]
  rw [hsplit, hterm_dx]
  have hb1 : |-(s / 2) *
      dxConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p| ≤
      (1 / 2) * M_gxlam := by
    rw [abs_mul, abs_neg, abs_div, habs_s, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(hMgxlam p hpD).1]
  have hb2 : |-(Real.exp (s * lam_p) - 1 - (s * lam_p) * Real.exp (s * lam_p)) /
      (2 * (Real.sin p.1) ^ 2)| ≤ (1 / 2) * Real.exp (2 * M_lam) * M_0 ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hsin1_pos)),
      div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hsin1_pos))]
    have hrem := abs_exp_sub_one_sub_mul_exp_le (s * lam_p)
    rw [habs_slam, hsq_slam] at hrem
    have h2 : lam_p ^ 2 ≤ (Real.sin p.1) ^ 2 * M_0 ^ 2 := by
      rw [hlamp_def]
      have hs2_sq : (Real.sin p.2) ^ 2 ≤ 1 := by nlinarith
      have hprod : (Real.sin p.1 * Real.sin p.2 * lam₀ p) ^ 2 =
          (Real.sin p.1) ^ 2 * ((Real.sin p.2) ^ 2 * (lam₀ p) ^ 2) := by ring
      rw [hprod]
      have hm : (Real.sin p.2) ^ 2 * (lam₀ p) ^ 2 ≤ 1 * M_0 ^ 2 :=
        mul_le_mul hs2_sq h0sq (sq_nonneg _) zero_le_one
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h3 : Real.exp (2 * |lam_p|) * lam_p ^ 2 ≤
        Real.exp (2 * M_lam) * ((Real.sin p.1) ^ 2 * M_0 ^ 2) :=
      mul_le_mul hexp_le2 h2 (sq_nonneg _) (Real.exp_pos _).le
    linarith
  have hb3 : |(1 / 2) * Real.exp (s * lam_p) *
      (-(s * lam_p) + s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p)| ≤
      (1 / 2) * Real.exp M_lam * (M_lam + M_x0) := by
    have hinner : |-(s * lam_p) + s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p| ≤
        M_lam + M_x0 := by
      have ht := abs_add_le (-(s * lam_p)) (s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p)
      rw [abs_neg, habs_slam] at ht
      have hterm2 : |s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p| ≤ M_x0 := by
        rw [abs_mul, abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hsin2_pos]
        have h1 : Real.sin p.2 * |Real.cos p.1| ≤ 1 := by nlinarith [abs_nonneg (Real.cos p.1)]
        have h2 := mul_le_mul h1 (hMx0 p hpD) (abs_nonneg _) zero_le_one
        linarith
      linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have hl : (1 / 2 : ℝ) * Real.exp (s * lam_p) ≤ (1 / 2 : ℝ) * Real.exp M_lam := by linarith
    exact mul_le_mul hl hinner (abs_nonneg _) (by linarith [Real.exp_pos M_lam])
  have htri1 := abs_add_le
    (-(s / 2) * dxConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p)
    (-(Real.exp (s * lam_p) - 1 - (s * lam_p) * Real.exp (s * lam_p)) /
        (2 * (Real.sin p.1) ^ 2) +
      (1 / 2) * Real.exp (s * lam_p) *
        (-(s * lam_p) + s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p))
  have htri2 := abs_add_le
    (-(Real.exp (s * lam_p) - 1 - (s * lam_p) * Real.exp (s * lam_p)) /
        (2 * (Real.sin p.1) ^ 2))
    ((1 / 2) * Real.exp (s * lam_p) *
      (-(s * lam_p) + s * Real.sin p.2 * Real.cos p.1 * dxConformal lam₀ p))
  linarith

private theorem coulombCotCancelX_dy_bound
    {s : ℝ} (hs : s ^ 2 = 1)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∃ C_dy ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |dyConformal (coulombCotCancelX s lam₀) p| ≤ C_dy := by
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs]; norm_num
    nlinarith [abs_nonneg s]
  have hlam2 : ContDiffOn ℝ 2 (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q) Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀
  have hdxlam1 : ContDiffOn ℝ 1
      (dxConformal (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q)) Ω' :=
    contDiffOn_dxConformal (k := 1) hO hlam2
  rcases exists_nonneg_bound_on_orbitRect (hlam2.continuousOn.mono hSub) with ⟨M_lam, _, hMlam⟩
  rcases exists_nonneg_bound_on_orbitRect (hlam₀.continuousOn.mono hSub) with ⟨M_0, hM0_nn, hM0⟩
  rcases exists_nonneg_bound_on_orbitRect
    ((contDiffOn_dyConformal (k := 0) hO (hlam₀.of_le (by norm_num))).continuousOn.mono hSub) with
    ⟨M_y0, hMy0_nn, hMy0⟩
  rcases exists_grad_bound_on_orbitRect hO hSub hdxlam1 with ⟨M_gxlam, hMgxlam_nn, hMgxlam⟩
  refine ⟨(1 / 2) * M_gxlam + (1 / 2) * Real.exp M_lam * (M_0 + M_y0), by positivity, fun p hp => ?_⟩
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hpΩ : p ∈ Ω' := hSub hpD
  have hsin1_pos : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
  have hsin2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hsin2_le : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
  have hcos1_abs : |Real.cos p.1| ≤ 1 := Real.abs_cos_le_one p.1
  have hcos2_abs : |Real.cos p.2| ≤ 1 := Real.abs_cos_le_one p.2
  obtain ⟨lam_p, hlamp_def⟩ : ∃ x : ℝ, x = Real.sin p.1 * Real.sin p.2 * lam₀ p := ⟨_, rfl⟩
  have hlamp_bd : |lam_p| ≤ M_lam := by rw [hlamp_def]; exact hMlam p hpD
  have habs_slam : |s * lam_p| = |lam_p| := by rw [abs_mul, habs_s, one_mul]
  have hexp_s_le : Real.exp (s * lam_p) ≤ Real.exp M_lam :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [habs_slam]; exact hlamp_bd))
  rcases coulombCotTermX_dx_dy_eq s hO hlam₀ hpΩ hsin1_pos.ne' with ⟨hterm_d, _, hterm_dy⟩
  dsimp only at hterm_dy
  rw [← hlamp_def] at hterm_dy
  have hdxlam_d : DifferentiableAt ℝ
      (directional (directions 0) (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p :=
    (hdxlam1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hsplit : dyConformal (coulombCotCancelX s lam₀) p =
      -(s / 2) * dyConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p +
        dyConformal (coulombCotTermX s lam₀) p := by
    unfold coulombCotCancelX dyConformal dxConformal
    rw [directional_add_real (directions 1)
      ((differentiableAt_const (-(s / 2))).fun_mul hdxlam_d) hterm_d,
      directional_mul_real (directions 1) (differentiableAt_const (-(s / 2))) hdxlam_d,
      directional_const, zero_mul, zero_add]
  rw [hsplit, hterm_dy]
  have hb1 : |-(s / 2) *
      dyConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p| ≤
      (1 / 2) * M_gxlam := by
    rw [abs_mul, abs_neg, abs_div, habs_s, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(hMgxlam p hpD).2]
  have hb2 : |(s / 2) * Real.exp (s * lam_p) * Real.cos p.1 *
      (Real.cos p.2 * lam₀ p + Real.sin p.2 * dyConformal lam₀ p)| ≤
      (1 / 2) * Real.exp M_lam * (M_0 + M_y0) := by
    have hinner : |Real.cos p.2 * lam₀ p + Real.sin p.2 * dyConformal lam₀ p| ≤ M_0 + M_y0 := by
      have ht := abs_add_le (Real.cos p.2 * lam₀ p) (Real.sin p.2 * dyConformal lam₀ p)
      rw [abs_mul, abs_mul, abs_of_pos hsin2_pos] at ht
      have h1 : |Real.cos p.2| * |lam₀ p| ≤ 1 * M_0 :=
        mul_le_mul hcos2_abs (hM0 p hpD) (abs_nonneg _) zero_le_one
      have h2 : Real.sin p.2 * |dyConformal lam₀ p| ≤ 1 * M_y0 :=
        mul_le_mul hsin2_le (hMy0 p hpD) (abs_nonneg _) zero_le_one
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_div, habs_s, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    have hl1 : (1 / 2 : ℝ) * Real.exp (s * lam_p) ≤ (1 / 2 : ℝ) * Real.exp M_lam := by linarith
    have hleft : (1 / 2 : ℝ) * Real.exp (s * lam_p) * |Real.cos p.1| ≤
        (1 / 2 : ℝ) * Real.exp M_lam * 1 :=
      mul_le_mul hl1 hcos1_abs (abs_nonneg _) (by linarith [Real.exp_pos M_lam])
    have hm := mul_le_mul hleft hinner (abs_nonneg _) (by linarith [Real.exp_pos M_lam])
    linarith
  have htri := abs_add_le
    (-(s / 2) * dyConformal (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p)
    ((s / 2) * Real.exp (s * lam_p) * Real.cos p.1 *
      (Real.cos p.2 * lam₀ p + Real.sin p.2 * dyConformal lam₀ p))
  linarith

private theorem coulombCotCancelX_value_and_deriv_bounds
    {s : ℝ} (hs : s ^ 2 = 1)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∃ C ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |coulombCotCancelX s lam₀ p| ≤ C * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal (coulombCotCancelX s lam₀) p| ≤ C ∧
      |dyConformal (coulombCotCancelX s lam₀) p| ≤ C := by
  rcases coulombCotCancelX_val_bound hs hO hSub hlam₀ with ⟨C_val, hCval_nn, hCval⟩
  rcases coulombCotCancelX_dx_bound hs hO hSub hlam₀ with ⟨C_dx, hCdx_nn, hCdx⟩
  rcases coulombCotCancelX_dy_bound hs hO hSub hlam₀ with ⟨C_dy, hCdy_nn, hCdy⟩
  refine ⟨C_val + C_dx + C_dy, by positivity, fun p hp => ?_⟩
  have hsin1_pos : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
  have hsin2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  refine ⟨(hCval p hp).trans ?_, (hCdx p hp).trans (by linarith), (hCdy p hp).trans (by linarith)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hsin1_pos.le hsin2_pos.le)

private theorem dx_dy_comp_swap {g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hg : DifferentiableAt ℝ g (p.2, p.1)) :
    dxConformal (fun q : OrbitPlane => g (q.2, q.1)) p = dyConformal g (p.2, p.1) ∧
    dyConformal (fun q : OrbitPlane => g (q.2, q.1)) p = dxConformal g (p.2, p.1) := by
  let sw : OrbitPlane →L[ℝ] OrbitPlane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hfd : HasFDerivAt (fun q : OrbitPlane => g (sw q))
      ((fderiv ℝ g (sw p)).comp sw) p :=
    hg.hasFDerivAt.comp p sw.hasFDerivAt
  unfold dxConformal dyConformal directional
  change (fderiv ℝ (fun q => g (sw q)) p) (directions 0) = _ ∧
    (fderiv ℝ (fun q => g (sw q)) p) (directions 1) = _
  rw [hfd.fderiv]
  simp [sw, directions, Prolate.radial, Prolate.polar]

private theorem coulombCotCancelY_value_and_deriv_bounds
    {s : ℝ} (hs : s ^ 2 = 1)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∃ C ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |coulombCotCancelY s lam₀ p| ≤ C * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal (coulombCotCancelY s lam₀) p| ≤ C ∧
      |dyConformal (coulombCotCancelY s lam₀) p| ≤ C := by
  let sw : OrbitPlane → OrbitPlane := fun q => (q.2, q.1)
  have hsw_cd : ContDiff ℝ 2 sw := contDiff_snd.prodMk contDiff_fst
  let Ω_sw : Set OrbitPlane := sw ⁻¹' Ω'
  have hO_sw : IsOpen Ω_sw := hO.preimage (continuous_snd.prodMk continuous_fst)
  have hSub_sw : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω_sw :=
    fun q ⟨hq1, hq2⟩ => hSub ⟨hq2, hq1⟩
  let lam₀_sw : OrbitPlane → ℝ := fun q => lam₀ (sw q)
  have hlam₀_sw : ContDiffOn ℝ 2 lam₀_sw Ω_sw :=
    hlam₀.comp hsw_cd.contDiffOn (fun _ h => h)
  rcases coulombCotCancelX_value_and_deriv_bounds hs hO_sw hSub_sw hlam₀_sw with ⟨C, hC_nn, hC⟩
  have hlam_cd : ContDiffOn ℝ 2 (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀
  have heq_on_oo : ∀ q ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      coulombCotCancelY s lam₀ q = coulombCotCancelX s lam₀_sw (q.2, q.1) := by
    intro q hq
    have hqΩ : q ∈ Ω' := hSub ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    have hlam_d : DifferentiableAt ℝ
        (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀ r) q :=
      (hlam_cd.contDiffAt (hO.mem_nhds hqΩ)).differentiableAt (by decide)
    have hdx_sw := (dx_dy_comp_swap (p := (q.2, q.1)) (by simpa using hlam_d)).1
    have hfn : (fun r : OrbitPlane => Real.sin r.1 * Real.sin r.2 * lam₀_sw r) =
        fun r : OrbitPlane =>
          (fun z : OrbitPlane => Real.sin z.1 * Real.sin z.2 * lam₀ z) (r.2, r.1) := by
      funext r; dsimp [lam₀_sw, sw]; ring
    unfold coulombCotCancelY coulombCotCancelX coulombCotTermX
    rw [hfn, hdx_sw]
    dsimp [lam₀_sw, sw]
    rw [mul_comm (Real.sin q.2) (Real.sin q.1)]
  have hcx_diff : ∀ r ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      DifferentiableAt ℝ (coulombCotCancelX s lam₀_sw) r := by
    intro r hr
    have hrΩ : r ∈ Ω_sw := hSub_sw ⟨Ioo_subset_Icc_self hr.1, Ioo_subset_Icc_self hr.2⟩
    have hsinr_ne : 2 * Real.sin r.1 ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hr.1.1 hr.1.2).ne'
    have hlam_sw_c2 : ContDiffOn ℝ 2
        (fun z : OrbitPlane => Real.sin z.1 * Real.sin z.2 * lam₀_sw z) Ω_sw :=
      (((Real.contDiff_sin.comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀_sw
    have hd1 : DifferentiableAt ℝ
        (dxConformal (fun z : OrbitPlane => Real.sin z.1 * Real.sin z.2 * lam₀_sw z)) r :=
      ((contDiffOn_dxConformal (k := 1) hO_sw hlam_sw_c2).contDiffAt
        (hO_sw.mem_nhds hrΩ)).differentiableAt (by decide)
    have hlam_r_d : DifferentiableAt ℝ
        (fun z : OrbitPlane => Real.sin z.1 * Real.sin z.2 * lam₀_sw z) r :=
      (hlam_sw_c2.contDiffAt (hO_sw.mem_nhds hrΩ)).differentiableAt (by decide)
    have hnum_d : DifferentiableAt ℝ
        (fun z : OrbitPlane =>
          (Real.exp (s * (Real.sin z.1 * Real.sin z.2 * lam₀_sw z)) - 1) * Real.cos z.1) r :=
      (((Real.differentiable_exp.differentiableAt.comp r
          ((differentiableAt_const s).fun_mul hlam_r_d)).fun_sub
        (differentiableAt_const 1)).fun_mul
        ((Real.differentiable_cos.comp differentiable_fst) r))
    have hden_d : DifferentiableAt ℝ (fun z : OrbitPlane => 2 * Real.sin z.1) r :=
      (differentiableAt_const 2).fun_mul
        ((Real.differentiable_sin.comp differentiable_fst) r)
    unfold coulombCotCancelX coulombCotTermX
    simp_rw [div_eq_mul_inv]
    exact ((differentiableAt_const (-(s / 2))).fun_mul hd1).fun_add
      (hnum_d.fun_mul ((hasDerivAt_inv hsinr_ne).comp_hasFDerivAt r hden_d.hasFDerivAt).differentiableAt)
  refine ⟨C, hC_nn, fun p hp => ?_⟩
  have hpsw : (p.2, p.1) ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi := ⟨hp.2, hp.1⟩
  have hCp := hC (p.2, p.1) hpsw
  have hev : coulombCotCancelY s lam₀ =ᶠ[𝓝 p]
      fun q => coulombCotCancelX s lam₀_sw (q.2, q.1) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using heq_on_oo q hq
  have hsw_d := dx_dy_comp_swap (p := p) (hcx_diff (p.2, p.1) hpsw)
  have hdx_eq : dxConformal (coulombCotCancelY s lam₀) p =
      dyConformal (coulombCotCancelX s lam₀_sw) (p.2, p.1) := by
    unfold dxConformal at *; rw [directional_congr (directions 0) hev]; exact hsw_d.1
  have hdy_eq : dyConformal (coulombCotCancelY s lam₀) p =
      dxConformal (coulombCotCancelX s lam₀_sw) (p.2, p.1) := by
    unfold dyConformal at *; rw [directional_congr (directions 1) hev]; exact hsw_d.2
  rw [heq_on_oo p hp, hdx_eq, hdy_eq]
  refine ⟨?_, hCp.2.2, hCp.2.1⟩
  calc |coulombCotCancelX s lam₀_sw (p.2, p.1)|
      ≤ C * (Real.sin p.2 * Real.sin p.1) := hCp.1
    _ = C * (Real.sin p.1 * Real.sin p.2) := by ring

/-- **Constructive Boyer–Lindquist Kerr–de Sitter Spin Subextremality and Nonsingular
Dirichlet Carter–Coulomb Boost**:
1. Across the entire 3-root Vieta parameter cone (`0 < l`, `0 ≤ r_m ≤ r_+ ≤ r_c`, `0 < r_+`),
   the Kerr–de Sitter spin satisfies `a² < r_+²` and `l a² < 1 / 4`;
2. At every point `p = (r, u)` with `0 < r`, `u² ≤ 1`, and `0 ≤ Δ_r(r)` (`0 ≤ Λ`, `0 ≤ M`),
   the Carter principal-tetrad boost components `P = (r² + a²) √Δ_u` and
   `Q = a √((1 - u²) Δ_r)` satisfy
   `P² - Q² = kdsMetricA Λ M a p = Σ (r² + a²) Ξ + 2 M r a² (1 - u²) > 0`
   (nonsingular across both black hole and cosmological ergoregions and right up to `∂D`),
   with `Q = 0` (`λ_KdS = 0`) on all horizons (`Δ_r = 0`) and polar axes (`u² = 1`). -/
theorem kds_subextremal_spin_lt_horizon_and_coulomb_boost_pos
    {l rm rp rc a2 : ℝ}
    (hl : 0 < l) (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (hp_le_c : rp ≤ rc)
    (ha2 : a2 = l * (rm * rp * rc * (rm + rp + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2) :
    (a2 < rp ^ 2 ∧ l * a2 < 1 / 4) ∧
    ∀ (Λ M a : ℝ) (p : OrbitPlane),
      0 ≤ Λ → 0 ≤ M → 0 < p.1 → p.2 ^ 2 ≤ 1 → 0 ≤ kdsDeltaR Λ M a p →
      let Pkds := (p.1 ^ 2 + a ^ 2) * Real.sqrt (kdsDeltaU Λ a p)
      let Qkds := a * Real.sqrt (kdsPolarB p * kdsDeltaR Λ M a p)
      Pkds ^ 2 - Qkds ^ 2 = kdsMetricA Λ M a p ∧
      kdsMetricA Λ M a p =
        kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a +
          2 * M * p.1 * a ^ 2 * kdsPolarB p ∧
      0 < Pkds ^ 2 - Qkds ^ 2 ∧
      ((kdsDeltaR Λ M a p = 0 ∨ p.2 ^ 2 = 1) → Qkds = 0) := by
  have hrc : 0 < rc := lt_of_lt_of_le hrp hp_le_c
  refine ⟨⟨kds_spin_sq_lt_horizon_sq hl hrm hm_le_p hrp hrc ha2 h1,
           kds_vieta_la2_lt_quarter hl hrm hm_le_p hrp hp_le_c ha2 h1⟩, ?_⟩
  intro Λ M a p hΛ hM hr hu hDr
  dsimp only
  have hDu_pos : 0 < kdsDeltaU Λ a p := kdsDeltaU_pos hΛ a p
  have hb_nn : 0 ≤ kdsPolarB p := by unfold kdsPolarB; linarith
  have hPsq : ((p.1 ^ 2 + a ^ 2) * Real.sqrt (kdsDeltaU Λ a p)) ^ 2 =
      (p.1 ^ 2 + a ^ 2) ^ 2 * kdsDeltaU Λ a p := by
    rw [mul_pow, Real.sq_sqrt hDu_pos.le]
  have hQsq : (a * Real.sqrt (kdsPolarB p * kdsDeltaR Λ M a p)) ^ 2 =
      a ^ 2 * (kdsPolarB p * kdsDeltaR Λ M a p) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hb_nn hDr)]
  have hPQ : ((p.1 ^ 2 + a ^ 2) * Real.sqrt (kdsDeltaU Λ a p)) ^ 2 -
      (a * Real.sqrt (kdsPolarB p * kdsDeltaR Λ M a p)) ^ 2 =
      kdsMetricA Λ M a p := by
    rw [hPsq, hQsq]; unfold kdsMetricA; ring
  have hA_expand : kdsMetricA Λ M a p =
      kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a +
        2 * M * p.1 * a ^ 2 * kdsPolarB p := by
    unfold kdsMetricA kdsDeltaU kdsPolarB kdsDeltaR kdsSigma kdsXi; ring
  have hA_pos : 0 < kdsMetricA Λ M a p := by
    rw [hA_expand]
    have hSig : 0 < kdsSigma a p := kdsSigma_pos hr
    have hXi : 0 < kdsXi Λ a := kdsXi_pos hΛ a
    have hr2a2 : 0 < p.1 ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg a)
    have ht1 : 0 < kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a :=
      mul_pos (mul_pos hSig hr2a2) hXi
    have ht2 : 0 ≤ 2 * M * p.1 * a ^ 2 * kdsPolarB p := by positivity
    linarith
  refine ⟨hPQ, hA_expand, by linarith, fun hbnd => ?_⟩
  rcases hbnd with hDr0 | hu1
  · rw [hDr0, mul_zero, Real.sqrt_zero, mul_zero]
  · have hb0 : kdsPolarB p = 0 := by unfold kdsPolarB; linarith
    rw [hb0, zero_mul, Real.sqrt_zero, mul_zero]

/-! ### 5. Automatic Horizon Zeroth Law, Axis Conical-Ratio Constancy, `N = 2` Gauss–Bonnet Weyl Positivity, and End-to-End Two-Horizon Petrov Type-D Uniqueness -/

private theorem uv_factorized_derivatives_on_open
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    {U V u₀ v₀ : OrbitPlane → ℝ}
    (hu₀ : ContDiffOn ℝ 3 u₀ Ω') (hv₀ : ContDiffOn ℝ 3 v₀ Ω')
    (hU_eq : ∀ q ∈ Ω', U q = Real.sin q.1 * u₀ q)
    (hV_eq : ∀ q ∈ Ω', V q = Real.sin q.2 * v₀ q) :
    ContDiffOn ℝ 3 U Ω' ∧ ContDiffOn ℝ 3 V Ω' ∧
    ∀ q ∈ Ω',
      dxConformal U q = Real.cos q.1 * u₀ q + Real.sin q.1 * dxConformal u₀ q ∧
      dyConformal U q = Real.sin q.1 * dyConformal u₀ q ∧
      dxConformal (dyConformal U) q =
        Real.cos q.1 * dyConformal u₀ q + Real.sin q.1 * dxConformal (dyConformal u₀) q ∧
      dxConformal V q = Real.sin q.2 * dxConformal v₀ q ∧
      dyConformal V q = Real.cos q.2 * v₀ q + Real.sin q.2 * dyConformal v₀ q ∧
      dxConformal (dyConformal V) q =
        Real.cos q.2 * dxConformal v₀ q + Real.sin q.2 * dxConformal (dyConformal v₀) q := by
  have hU3 : ContDiffOn ℝ 3 U Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).contDiffOn).mul hu₀).congr hU_eq
  have hV3 : ContDiffOn ℝ 3 V Ω' :=
    (((Real.contDiff_sin.comp contDiff_snd).contDiffOn).mul hv₀).congr hV_eq
  have hdyu_c2 : ContDiffOn ℝ 2 (dyConformal u₀) Ω' := contDiffOn_dyConformal (k := 2) hO hu₀
  have hdyv_c2 : ContDiffOn ℝ 2 (dyConformal v₀) Ω' := contDiffOn_dyConformal (k := 2) hO hv₀
  have hU_ev : ∀ q ∈ Ω', U =ᶠ[𝓝 q] fun r => Real.sin r.1 * u₀ r :=
    fun q hq => Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hO.mem_nhds hq, hU_eq⟩
  have hV_ev : ∀ q ∈ Ω', V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
    fun q hq => Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hO.mem_nhds hq, hV_eq⟩
  have hdyU_on : ∀ q ∈ Ω', dyConformal U q = Real.sin q.1 * dyConformal u₀ q := by
    intro q hq
    have hs1_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
      (Real.differentiable_sin.comp differentiable_fst) q
    have hu_d : DifferentiableAt ℝ u₀ q :=
      (hu₀.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
    have hsin1 := (dx_dy_sin_fst q).2.1
    unfold dyConformal at hsin1 ⊢
    rw [directional_congr (directions 1) (hU_ev q hq),
      directional_mul_real (directions 1) hs1_d hu_d, hsin1]
    ring
  have hdyV_on : ∀ q ∈ Ω', dyConformal V q =
      Real.cos q.2 * v₀ q + Real.sin q.2 * dyConformal v₀ q := by
    intro q hq
    have hs2_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
      (Real.differentiable_sin.comp differentiable_snd) q
    have hv_d : DifferentiableAt ℝ v₀ q :=
      (hv₀.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
    have hsin2 := (dx_dy_sin_snd q).2.1
    unfold dyConformal at hsin2 ⊢
    rw [directional_congr (directions 1) (hV_ev q hq),
      directional_mul_real (directions 1) hs2_d hv_d, hsin2]
  refine ⟨hU3, hV3, fun q hq => ?_⟩
  have hs1_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
    (Real.differentiable_sin.comp differentiable_fst) q
  have hs2_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
    (Real.differentiable_sin.comp differentiable_snd) q
  have hc2_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.cos r.2) q :=
    (Real.differentiable_cos.comp differentiable_snd) q
  have hu_d : DifferentiableAt ℝ u₀ q :=
    (hu₀.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
  have hv_d : DifferentiableAt ℝ v₀ q :=
    (hv₀.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
  have hdyu_d : DifferentiableAt ℝ (dyConformal u₀) q :=
    (hdyu_c2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
  have hdyv_d : DifferentiableAt ℝ (dyConformal v₀) q :=
    (hdyv_c2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)
  have hdxU : dxConformal U q = Real.cos q.1 * u₀ q + Real.sin q.1 * dxConformal u₀ q := by
    have hs1 := (dx_dy_sin_fst q).1
    unfold dxConformal at hs1 ⊢
    rw [directional_congr (directions 0) (hU_ev q hq),
      directional_mul_real (directions 0) hs1_d hu_d, hs1]
  have hdxV : dxConformal V q = Real.sin q.2 * dxConformal v₀ q := by
    have hs2 := (dx_dy_sin_snd q).1
    unfold dxConformal at hs2 ⊢
    rw [directional_congr (directions 0) (hV_ev q hq),
      directional_mul_real (directions 0) hs2_d hv_d, hs2]
    ring
  have hdyU_ev : dyConformal U =ᶠ[𝓝 q] fun r => Real.sin r.1 * dyConformal u₀ r :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hO.mem_nhds hq, hdyU_on⟩
  have hdyV_ev : dyConformal V =ᶠ[𝓝 q]
      fun r => Real.cos r.2 * v₀ r + Real.sin r.2 * dyConformal v₀ r :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hO.mem_nhds hq, hdyV_on⟩
  have hdxdyU : dxConformal (dyConformal U) q =
      Real.cos q.1 * dyConformal u₀ q + Real.sin q.1 * dxConformal (dyConformal u₀) q := by
    have hs1 := (dx_dy_sin_fst q).1
    unfold dxConformal at hs1 ⊢
    rw [directional_congr (directions 0) hdyU_ev,
      directional_mul_real (directions 0) hs1_d hdyu_d, hs1]
  have hdxdyV : dxConformal (dyConformal V) q =
      Real.cos q.2 * dxConformal v₀ q + Real.sin q.2 * dxConformal (dyConformal v₀) q := by
    have hs2 := (dx_dy_sin_snd q).1
    have hc2 := (dx_dy_sin_snd q).2.2.1
    unfold dxConformal at hs2 hc2 ⊢
    rw [directional_congr (directions 0) hdyV_ev,
      directional_add_real (directions 0) (hc2_d.fun_mul hv_d) (hs2_d.fun_mul hdyv_d),
      directional_mul_real (directions 0) hc2_d hv_d,
      directional_mul_real (directions 0) hs2_d hdyv_d, hc2, hs2]
    ring
  exact ⟨hdxU, hdyU_on q hq, hdxdyU, hdxV, hdyV_on q hq, hdxdyV⟩

/-- **Automatic Horizon Zeroth Law and Polar-Axis Conical-Ratio Boundary Decay**:
For every smooth two-horizon conformal Einstein exterior (`SmoothTwoHorizonConformalEinstein`),
evaluating the continuous extension `μ · virasoroIm = 0` along the four sides of `[0, π]²`
together with `ℤ₂ × ℤ₂` Neumann reflection symmetry forces:
1. `dyConformal a - dyConformal u₀ / u₀ = 0` along both horizons `x ∈ {0, π}` (the **Horizon
   Zeroth Law** `∂_y ln(u₀ e^{-a}) = 0`, i.e., constant surface gravity on `H_b` and `H_c`)
   and along both polar axes `y ∈ {0, π}`;
2. `dxConformal a - dxConformal v₀ / v₀ = 0` along both polar axes `y ∈ {0, π}` (constant
   polar-axis conical ratio `∂_x ln(v₀ e^{-a}) = 0`) and along both horizons `x ∈ {0, π}`;
3. Consequently both differences decay like `O(sin x · sin y)` uniformly on `[0, π]²`. -/
theorem smoothTwoHorizon_virasoro_zerothLaw_and_axisRatio
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ∃ (Ω_pos : Set OrbitPlane) (u₀ v₀ lam₀ jx₀ jy₀ : OrbitPlane → ℝ) (C_f : ℝ),
      IsOpen Ω_pos ∧
      orbitRect 0 Real.pi 0 Real.pi ⊆ Ω_pos ∧
      ContDiffOn ℝ 3 u₀ Ω_pos ∧
      ContDiffOn ℝ 3 v₀ Ω_pos ∧
      ContDiffOn ℝ 3 a Ω_pos ∧
      ContDiffOn ℝ 3 lam₀ Ω_pos ∧
      ContDiffOn ℝ 1 jx₀ Ω_pos ∧
      ContDiffOn ℝ 1 jy₀ Ω_pos ∧
      (∀ q ∈ Ω_pos, 0 < u₀ q ∧ 0 < v₀ q) ∧
      (∀ q ∈ Ω_pos, U q = Real.sin q.1 * u₀ q ∧ V q = Real.sin q.2 * v₀ q ∧
        lam q = Real.sin q.1 * Real.sin q.2 * lam₀ q) ∧
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        dxConformal Y p / (V p) ^ 2 = Real.sin p.1 * Real.sin p.2 * jx₀ p ∧
        dyConformal Y p / (V p) ^ 2 = Real.sin p.2 * jy₀ p) ∧
      (∀ y ∈ Icc 0 Real.pi,
        dyConformal a (0, y) - dyConformal u₀ (0, y) / u₀ (0, y) = 0 ∧
        dyConformal a (Real.pi, y) - dyConformal u₀ (Real.pi, y) / u₀ (Real.pi, y) = 0) ∧
      (∀ x ∈ Icc 0 Real.pi,
        dxConformal a (x, 0) - dxConformal v₀ (x, 0) / v₀ (x, 0) = 0 ∧
        dxConformal a (x, Real.pi) - dxConformal v₀ (x, Real.pi) / v₀ (x, Real.pi) = 0) ∧
      0 ≤ C_f ∧
      ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
        |dxConformal a p - dxConformal v₀ p / v₀ p| ≤ C_f * (Real.sin p.1 * Real.sin p.2) ∧
        |dyConformal a p - dyConformal u₀ p / u₀ p| ≤ C_f * (Real.sin p.1 * Real.sin p.2) := by
  rcases hS with ⟨hμ, _hΛ, Ω, u₀, v₀, lam₀, jx₀, jy₀,
    hO, hSub, hu₀3, hv₀3, ha3, hlam₀3, hjx₀1, hjy₀1, _hY3,
    hu₀_posD, hv₀_posD, hU_eq, hV_eq, hlam_eq, hYx_eq, hYy_eq,
    ha_nx, ha_ny, hv₀_nx, hu₀_ny,
    _heqV, _heqU, _heqY, _heqA, _hvirS, hvirI, _hCoul, _hAxis2pi⟩
  let Ω_pos : Set OrbitPlane := interior {q ∈ Ω | 0 < u₀ q ∧ 0 < v₀ q}
  have hO_pos : IsOpen Ω_pos := isOpen_interior
  have hPos_sub : Ω_pos ⊆ Ω := fun q hq => ( interior_subset hq ).1
  have hPos_uv : ∀ q ∈ Ω_pos, 0 < u₀ q ∧ 0 < v₀ q := fun q hq => (interior_subset hq).2
  have hSub_pos : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω_pos := by
    intro q hq
    have hqΩ : q ∈ Ω := hSub hq
    have hu_nh : ∀ᶠ r in 𝓝 q, 0 < u₀ r :=
      ((hu₀3.continuousOn.continuousAt (hO.mem_nhds hqΩ)).tendsto).eventually
        (lt_mem_nhds (hu₀_posD q hq))
    have hv_nh : ∀ᶠ r in 𝓝 q, 0 < v₀ r :=
      ((hv₀3.continuousOn.continuousAt (hO.mem_nhds hqΩ)).tendsto).eventually
        (lt_mem_nhds (hv₀_posD q hq))
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hO.mem_nhds hqΩ, hu_nh, hv_nh] with r hrΩ hru hrv using ⟨hrΩ, hru, hrv⟩
  rcases uv_factorized_derivatives_on_open hO hu₀3 hv₀3 hU_eq hV_eq with ⟨hU3, hV3, huv_d⟩
  let W_reg : OrbitPlane → ℝ := fun q =>
    2 * (U q * dxConformal (dyConformal V) q + V q * dxConformal (dyConformal U) q) -
      2 * (dxConformal U q * V q + U q * dxConformal V q) * dyConformal a q -
      2 * (dyConformal U q * V q + U q * dyConformal V q) * dxConformal a q +
      U q * V q * (Real.sin q.1 * Real.sin q.2 * jx₀ q) * (Real.sin q.2 * jy₀ q)
  have hW_cont : ContinuousOn W_reg (orbitRect 0 Real.pi 0 Real.pi) := by
    have hdyV2 : ContDiffOn ℝ 2 (dyConformal V) Ω := contDiffOn_dyConformal (k := 2) hO hV3
    have hdyU2 : ContDiffOn ℝ 2 (dyConformal U) Ω := contDiffOn_dyConformal (k := 2) hO hU3
    have hdxdyV : ContinuousOn (dxConformal (dyConformal V)) Ω :=
      (contDiffOn_dxConformal (k := 1) hO hdyV2).continuousOn
    have hdxdyU : ContinuousOn (dxConformal (dyConformal U)) Ω :=
      (contDiffOn_dxConformal (k := 1) hO hdyU2).continuousOn
    have hdxU_c : ContinuousOn (dxConformal U) Ω :=
      (contDiffOn_dxConformal (k := 2) hO hU3).continuousOn
    have hdyU_c : ContinuousOn (dyConformal U) Ω := hdyU2.continuousOn
    have hdxV_c : ContinuousOn (dxConformal V) Ω :=
      (contDiffOn_dxConformal (k := 2) hO hV3).continuousOn
    have hdyV_c : ContinuousOn (dyConformal V) Ω := hdyV2.continuousOn
    have hdxa_c : ContinuousOn (dxConformal a) Ω :=
      (contDiffOn_dxConformal (k := 2) hO ha3).continuousOn
    have hdya_c : ContinuousOn (dyConformal a) Ω :=
      (contDiffOn_dyConformal (k := 2) hO ha3).continuousOn
    have hs1_c : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) Ω :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2_c : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) Ω :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hW_Ω : ContinuousOn W_reg Ω :=
      ((((continuousOn_const.mul ((hU3.continuousOn.mul hdxdyV).add (hV3.continuousOn.mul hdxdyU))).sub
          ((continuousOn_const.mul ((hdxU_c.mul hV3.continuousOn).add (hU3.continuousOn.mul hdxV_c))).mul hdya_c)).sub
        ((continuousOn_const.mul ((hdyU_c.mul hV3.continuousOn).add (hU3.continuousOn.mul hdyV_c))).mul hdxa_c)).add
        (((hU3.continuousOn.mul hV3.continuousOn).mul ((hs1_c.mul hs2_c).mul hjx₀1.continuousOn)).mul
          (hs2_c.mul hjy₀1.continuousOn)))
    exact hW_Ω.mono hSub
  have hW_ioo : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, W_reg p = 0 := by
    intro p hp
    have hpΩ : p ∈ Ω := hSub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVp_pos : 0 < V p := by
      rw [hV_eq p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
        (hv₀_posD p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    have hVp2 : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVp_pos.ne'
    have hYx_p : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) := by
      have h := hYx_eq p hp; field_simp [hVp2] at h; linarith
    have hYy_p : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) := by
      have h := hYy_eq p hp; field_simp [hVp2] at h; linarith
    have hv := hvirI p hp
    unfold virasoroIm at hv
    have hmul : μ * virasoroIm μ U V a Y p = 0 := by rw [hvirI p hp, mul_zero]
    unfold virasoroIm at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul, hYx_p, hYy_p] at hmul
    dsimp only [W_reg]
    have htw : (U p / (V p) ^ 3) * ((V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p)) *
        ((V p) ^ 2 * (Real.sin p.2 * jy₀ p)) =
        U p * V p * (Real.sin p.1 * Real.sin p.2 * jx₀ p) * (Real.sin p.2 * jy₀ p) := by
      field_simp [hVp_pos.ne']
    linarith
  have hW_zero : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, W_reg p = 0 :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      hW_cont continuousOn_const hW_ioo
  let f₁ : OrbitPlane → ℝ := fun q => dxConformal a q - dxConformal v₀ q / v₀ q
  let f₂ : OrbitPlane → ℝ := fun q => dyConformal a q - dyConformal u₀ q / u₀ q
  have hf₁_c2 : ContDiffOn ℝ 2 f₁ Ω_pos :=
    (contDiffOn_dxConformal (k := 2) hO_pos (ha3.mono hPos_sub)).sub
      ((contDiffOn_dxConformal (k := 2) hO_pos (hv₀3.mono hPos_sub)).div
        ((hv₀3.mono hPos_sub).of_le (by norm_num)) (fun q hq => (hPos_uv q hq).2.ne'))
  have hf₂_c2 : ContDiffOn ℝ 2 f₂ Ω_pos :=
    (contDiffOn_dyConformal (k := 2) hO_pos (ha3.mono hPos_sub)).sub
      ((contDiffOn_dyConformal (k := 2) hO_pos (hu₀3.mono hPos_sub)).div
        ((hu₀3.mono hPos_sub).of_le (by norm_num)) (fun q hq => (hPos_uv q hq).1.ne'))
  have hf₁_x0 : ∀ y ∈ Icc 0 Real.pi, f₁ (0, y) = 0 ∧ f₁ (Real.pi, y) = 0 := by
    intro y hy
    dsimp only [f₁]
    rw [(ha_nx y hy).1, (ha_nx y hy).2, (hv₀_nx y hy).1, (hv₀_nx y hy).2]
    simp
  have hf₂_y0 : ∀ x ∈ Icc 0 Real.pi, f₂ (x, 0) = 0 ∧ f₂ (x, Real.pi) = 0 := by
    intro x hx
    dsimp only [f₂]
    rw [(ha_ny x hx).1, (ha_ny x hx).2, (hu₀_ny x hx).1, (hu₀_ny x hx).2]
    simp
  have hf₂_x0 : ∀ y ∈ Icc 0 Real.pi, f₂ (0, y) = 0 ∧ f₂ (Real.pi, y) = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · exact ⟨(hf₂_y0 0 ⟨le_rfl, Real.pi_pos.le⟩).1,
             (hf₂_y0 Real.pi ⟨Real.pi_pos.le, le_rfl⟩).1⟩
    · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
      · exact ⟨(hf₂_y0 0 ⟨le_rfl, Real.pi_pos.le⟩).2,
               (hf₂_y0 Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2⟩
      · have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_gt hy_lt
        have hp0D : ((0 : ℝ), y) ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨⟨le_rfl, Real.pi_pos.le⟩, hy⟩
        have hppiD : (Real.pi, y) ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨⟨Real.pi_pos.le, le_rfl⟩, hy⟩
        have hw0 := hW_zero (0, y) hp0D
        have hwpi := hW_zero (Real.pi, y) hppiD
        rcases huv_d (0, y) (hSub hp0D) with ⟨hdxU0, hdyU0, hdxdyU0, hdxV0, hdyV0, hdxdyV0⟩
        rcases huv_d (Real.pi, y) (hSub hppiD) with
          ⟨hdxUpi, hdyUpi, hdxdyUpi, hdxVpi, hdyVpi, hdxdyVpi⟩
        dsimp only [W_reg] at hw0 hwpi
        rw [hU_eq (0, y) (hSub hp0D), hV_eq (0, y) (hSub hp0D),
          hdxU0, hdyU0, hdxdyU0, hdxV0, hdxdyV0] at hw0
        rw [hU_eq (Real.pi, y) (hSub hppiD), hV_eq (Real.pi, y) (hSub hppiD),
          hdxUpi, hdyUpi, hdxdyUpi, hdxVpi, hdxdyVpi] at hwpi
        simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
          zero_mul, mul_zero, zero_add, add_zero, one_mul, neg_one_mul] at hw0 hwpi
        have hv0_pos := hv₀_posD (0, y) hp0D
        have hvpi_pos := hv₀_posD (Real.pi, y) hppiD
        have hu0_ne := (hu₀_posD (0, y) hp0D).ne'
        have hupi_ne := (hu₀_posD (Real.pi, y) hppiD).ne'
        have hfac0 : 2 * (Real.sin y * v₀ (0, y)) ≠ 0 :=
          mul_ne_zero two_ne_zero (mul_pos hsiny hv0_pos).ne'
        have hfacpi : 2 * (Real.sin y * v₀ (Real.pi, y)) ≠ 0 :=
          mul_ne_zero two_ne_zero (mul_pos hsiny hvpi_pos).ne'
        have hlin0 : dyConformal u₀ (0, y) - u₀ (0, y) * dyConformal a (0, y) = 0 := by
          apply mul_left_cancel₀ hfac0; linarith
        have hlinpi : dyConformal u₀ (Real.pi, y) -
            u₀ (Real.pi, y) * dyConformal a (Real.pi, y) = 0 := by
          apply mul_left_cancel₀ hfacpi; linarith
        dsimp only [f₂]
        refine ⟨?_, ?_⟩
        · field_simp [hu0_ne]; linarith
        · field_simp [hupi_ne]; linarith
  have hf₁_y0 : ∀ x ∈ Icc 0 Real.pi, f₁ (x, 0) = 0 ∧ f₁ (x, Real.pi) = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · exact ⟨(hf₁_x0 0 ⟨le_rfl, Real.pi_pos.le⟩).1,
             (hf₁_x0 Real.pi ⟨Real.pi_pos.le, le_rfl⟩).1⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact ⟨(hf₁_x0 0 ⟨le_rfl, Real.pi_pos.le⟩).2,
               (hf₁_x0 Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2⟩
      · have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_gt hx_lt
        have hp0D : (x, (0 : ℝ)) ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨hx, ⟨le_rfl, Real.pi_pos.le⟩⟩
        have hppiD : (x, Real.pi) ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨hx, ⟨Real.pi_pos.le, le_rfl⟩⟩
        have hw0 := hW_zero (x, 0) hp0D
        have hwpi := hW_zero (x, Real.pi) hppiD
        rcases huv_d (x, 0) (hSub hp0D) with ⟨hdxU0, hdyU0, hdxdyU0, hdxV0, hdyV0, hdxdyV0⟩
        rcases huv_d (x, Real.pi) (hSub hppiD) with
          ⟨hdxUpi, hdyUpi, hdxdyUpi, hdxVpi, hdyVpi, hdxdyVpi⟩
        dsimp only [W_reg] at hw0 hwpi
        rw [hU_eq (x, 0) (hSub hp0D), hV_eq (x, 0) (hSub hp0D),
          hdxU0, hdyU0, hdxdyU0, hdxV0, hdyV0, hdxdyV0] at hw0
        rw [hU_eq (x, Real.pi) (hSub hppiD), hV_eq (x, Real.pi) (hSub hppiD),
          hdxUpi, hdyUpi, hdxdyUpi, hdxVpi, hdyVpi, hdxdyVpi] at hwpi
        simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
          zero_mul, mul_zero, zero_add, add_zero, one_mul, neg_one_mul] at hw0 hwpi
        have hu0_pos := hu₀_posD (x, 0) hp0D
        have hupi_pos := hu₀_posD (x, Real.pi) hppiD
        have hv0_ne := (hv₀_posD (x, 0) hp0D).ne'
        have hvpi_ne := (hv₀_posD (x, Real.pi) hppiD).ne'
        have hfac0 : 2 * (Real.sin x * u₀ (x, 0)) ≠ 0 :=
          mul_ne_zero two_ne_zero (mul_pos hsinx hu0_pos).ne'
        have hfacpi : 2 * (Real.sin x * u₀ (x, Real.pi)) ≠ 0 :=
          mul_ne_zero two_ne_zero (mul_pos hsinx hupi_pos).ne'
        have hlin0 : dxConformal v₀ (x, 0) - v₀ (x, 0) * dxConformal a (x, 0) = 0 := by
          apply mul_left_cancel₀ hfac0; linarith
        have hlinpi : dxConformal v₀ (x, Real.pi) -
            v₀ (x, Real.pi) * dxConformal a (x, Real.pi) = 0 := by
          apply mul_left_cancel₀ hfacpi; linarith
        dsimp only [f₁]
        refine ⟨?_, ?_⟩
        · field_simp [hv0_ne]; linarith
        · field_simp [hvpi_ne]; linarith
  rcases abs_le_const_mul_sin_mul_sin_of_vanish_boundary hO_pos hSub_pos hf₁_c2 hf₁_x0 hf₁_y0 with
    ⟨C₁, hC₁_nn, hC₁⟩
  rcases abs_le_const_mul_sin_mul_sin_of_vanish_boundary hO_pos hSub_pos hf₂_c2 hf₂_x0 hf₂_y0 with
    ⟨C₂, hC₂_nn, hC₂⟩
  refine ⟨Ω_pos, u₀, v₀, lam₀, jx₀, jy₀, C₁ + C₂,
    hO_pos, hSub_pos, hu₀3.mono hPos_sub, hv₀3.mono hPos_sub, ha3.mono hPos_sub,
    hlam₀3.mono hPos_sub, hjx₀1.mono hPos_sub, hjy₀1.mono hPos_sub,
    hPos_uv, fun q hq => ⟨hU_eq q (hPos_sub hq), hV_eq q (hPos_sub hq), hlam_eq q (hPos_sub hq)⟩,
    fun p hp => ⟨hYx_eq p hp, hYy_eq p hp⟩,
    hf₂_x0, hf₁_y0, by positivity, fun p hp => ?_⟩
  have hsin_nn : 0 ≤ Real.sin p.1 * Real.sin p.2 :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2)
      (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
  exact ⟨(hC₁ p hp).trans (mul_le_mul_of_nonneg_right (by linarith) hsin_nn),
         (hC₂ p hp).trans (mul_le_mul_of_nonneg_right (by linarith) hsin_nn)⟩

/-- **Automatic `N = 2` Gauss–Bonnet Weyl Positivity and Interior Non-Vanishing (`Lemma I` Base)**:
For every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`:
1. The `N = 2` Gauss–Bonnet Weyl integral satisfies
   `∫_{(0, π)²} e^{2a} Re E = (Λ / 3) ∫_{[0, π]²} e^{2a} > 0`;
2. Consequently there automatically exists an interior point `p₀ ∈ (0, π)²` with
   `0 < (wirtingerSelfDualWeyl μ Λ U V a Y p₀).re` and `wirtingerSelfDualWeyl μ Λ U V a Y p₀ ≠ 0`. -/
theorem smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ((∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re) =
      (Λ / 3) * ∫ p in orbitRect 0 Real.pi 0 Real.pi, Real.exp (2 * a p)) ∧
    0 < (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re) ∧
    ∃ p₀ ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      0 < (wirtingerSelfDualWeyl μ Λ U V a Y p₀).re ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p₀ ≠ 0 := by
  rcases hS with ⟨hμ, hΛ, Ω, u₀, v₀, _lam₀, _jx₀, _jy₀,
    hO, hSub, hu₀3, hv₀3, ha3, _hlam₀3, _hjx₀1, _hjy₀1, hY3,
    hu₀_posD, hv₀_posD, hU_eq, hV_eq, _hlam_eq, _hYx_eq, _hYy_eq,
    ha_nx, ha_ny, _hv₀_nx, _hu₀_ny,
    _heqV, _heqU, _heqY, heqA, _hvirS, _hvirI, _hCoul, _hAxis2pi⟩
  rcases uv_factorized_derivatives_on_open hO hu₀3 hv₀3 hU_eq hV_eq with ⟨hU3, hV3, _⟩
  let H : OrbitPlane → ℝ := fun q => (Λ / 3) * Real.exp (2 * a q) + conformalLaplacian μ a q
  have ha2 : ContDiffOn ℝ 2 a Ω := ha3.of_le (by norm_num)
  have hLap_cont : ContinuousOn (conformalLaplacian μ a) (orbitRect 0 Real.pi 0 Real.pi) := by
    have hc : ContinuousOn (conformalLaplacian μ a) Ω :=
      (continuousOn_const.mul
          (contDiffOn_dxConformal (k := 0) hO (contDiffOn_dxConformal (k := 1) hO ha2)).continuousOn).add
        (contDiffOn_dyConformal (k := 0) hO (contDiffOn_dyConformal (k := 1) hO ha2)).continuousOn
    exact hc.mono hSub
  have hexp_cont : ContinuousOn (fun q => Real.exp (2 * a q)) (orbitRect 0 Real.pi 0 Real.pi) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ha2.continuousOn)).mono hSub
  have hH_cont : ContinuousOn H (orbitRect 0 Real.pi 0 Real.pi) :=
    (continuousOn_const.mul hexp_cont).add hLap_cont
  have hEre_on : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re = H p := by
    intro p hp
    have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hnhΩ := hO.mem_nhds hpΩ
    have hnhI := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
    have hUp_ne : U p ≠ 0 := by
      rw [hU_eq p hpΩ]
      exact (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_posD p hpD)).ne'
    have hVp_ne : V p ≠ 0 := by
      rw [hV_eq p hpΩ]
      exact (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_posD p hpD)).ne'
    have hre := (wirtingerSelfDualWeyl_re_im_eq (Λ := Λ) (a := a) (Y := Y) hμ hUp_ne hVp_ne).1
    rw [heqA p hp, sub_zero] at hre
    exact hre
  have hInt_eq :
      (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re) =
      (Λ / 3) * ∫ p in orbitRect 0 Real.pi 0 Real.pi, Real.exp (2 * a p) := by
    have hcongr := setIntegral_congr_fun (μ := volume)
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet hEre_on
    rw [hcongr, setIntegral_Ioo_prod_eq_orbitRect]
    have hi1 : IntegrableOn (fun q => (Λ / 3) * Real.exp (2 * a q))
        (orbitRect 0 Real.pi 0 Real.pi) volume :=
      (continuousOn_const.mul hexp_cont).integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
    have hi2 : IntegrableOn (conformalLaplacian μ a) (orbitRect 0 Real.pi 0 Real.pi) volume :=
      hLap_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
    have hLap0 := rect_conformalLaplacian_integral_eq_zero μ Real.pi_pos.le Real.pi_pos.le
      hO hSub ha2
      (fun y hy => by rw [(ha_nx y hy).2, (ha_nx y hy).1])
      (fun x hx => by rw [(ha_ny x hx).2, (ha_ny x hx).1])
    dsimp only [H]
    rw [integral_add hi1 hi2, hLap0, add_zero, integral_const_mul]
  have hInt_exp_pos : 0 < ∫ p in orbitRect 0 Real.pi 0 Real.pi, Real.exp (2 * a p) := by
    have hnn : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, 0 ≤ Real.exp (2 * a p) :=
      fun p _ => (Real.exp_pos _).le
    have hge : 0 ≤ ∫ p in orbitRect 0 Real.pi 0 Real.pi, Real.exp (2 * a p) :=
      setIntegral_nonneg (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hnn
    rcases lt_or_eq_of_le hge with hpos | hzero
    · exact hpos
    · have hall0 := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
        Real.pi_pos Real.pi_pos hexp_cont hnn hzero.symm
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ orbitRect 0 Real.pi 0 Real.pi :=
        ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩
      exact absurd (hall0 (0, 0) h00) (Real.exp_pos _).ne'
  have hInt_pos : 0 < ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re := by
    rw [hInt_eq]; positivity
  refine ⟨hInt_eq, hInt_pos, ?_⟩
  by_contra hno
  push Not at hno
  have hnonpos : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re ≤ 0 := by
    intro p hp
    rcases le_or_gt (wirtingerSelfDualWeyl μ Λ U V a Y p).re 0 with hle | hgt
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
    · exfalso
      have hEz := hno p hp hgt
      rw [hEz, Complex.zero_re] at hgt
      exact lt_irrefl 0 hgt
  have hH_nonpos : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, H p ≤ 0 := by
    have hnn := continuousOn_orbitRect_nonneg_of_Ioo_nonneg Real.pi_pos Real.pi_pos
      hH_cont.neg (fun q hq => neg_nonneg.mpr (by rw [← hEre_on q hq]; exact hnonpos q hq))
    exact fun p hp => neg_nonneg.mp (hnn p hp)
  have hInt_le0 : (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re) ≤ 0 := by
    have hcongr := setIntegral_congr_fun (μ := volume)
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet hEre_on
    rw [hcongr, setIntegral_Ioo_prod_eq_orbitRect]
    have hnn : (0 : ℝ) ≤ ∫ p in orbitRect 0 Real.pi 0 Real.pi, -H p :=
      setIntegral_nonneg (orbitRect_measurableSet 0 Real.pi 0 Real.pi)
        (fun p hp => neg_nonneg.mpr (hH_nonpos p hp))
    rw [integral_neg] at hnn
    linarith
  linarith

private theorem smoothTwoHorizon_T1_T2_re_im_decomp
    {μ : ℝ} (hμ : μ ≠ 0)
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {U V a Y lam u₀ v₀ lam₀ jx₀ jy₀ : OrbitPlane → ℝ}
    (hu₀ : ContDiffOn ℝ 3 u₀ Ω') (hv₀ : ContDiffOn ℝ 3 v₀ Ω')
    (hPos_uv : ∀ q ∈ Ω', 0 < u₀ q ∧ 0 < v₀ q)
    (hUVW : ∀ q ∈ Ω', U q = Real.sin q.1 * u₀ q ∧ V q = Real.sin q.2 * v₀ q ∧
      lam q = Real.sin q.1 * Real.sin q.2 * lam₀ q)
    (hYx : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dxConformal Y p / (V p) ^ 2 = Real.sin p.1 * Real.sin p.2 * jx₀ p)
    (hYy : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dyConformal Y p / (V p) ^ 2 = Real.sin p.2 * jy₀ p) :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let f₁ := dxConformal a p - dxConformal v₀ p / v₀ p
      let f₂ := dyConformal a p - dyConformal u₀ p / u₀ p
      let Sr_re := (1 / 2) * μ⁻¹ * (dxConformal v₀ p / v₀ p - dxConformal u₀ p / u₀ p)
      let Sr_im := -(1 / 2) * (dyConformal v₀ p / v₀ p - dyConformal u₀ p / u₀ p)
      let jr_re := (1 / 2) * μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)
      let jr_im := -(1 / 2) * (Real.sin p.2 * jy₀ p)
      (coulombFrameDefectT1 μ U V a Y lam p).re =
          μ⁻¹ * f₁ + μ⁻¹ * coulombCotCancelX (-1) lam₀ p -
            (Real.exp (-lam p) - 1) * (Sr_re - jr_im) ∧
      (coulombFrameDefectT1 μ U V a Y lam p).im =
          f₂ - μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p) + coulombCotCancelY (-1) lam₀ p -
            (Real.exp (-lam p) - 1) * (Sr_im + jr_re) ∧
      (coulombFrameDefectT2 μ U V a Y lam p).re =
          μ⁻¹ * f₁ + μ⁻¹ * coulombCotCancelX 1 lam₀ p -
            (Real.exp (lam p) - 1) * (Sr_re + jr_im) ∧
      (coulombFrameDefectT2 μ U V a Y lam p).im =
          -f₂ - μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p) - coulombCotCancelY 1 lam₀ p -
            (Real.exp (lam p) - 1) * (-Sr_im + jr_re) ∧
      (Real.sin p.1 * Real.sin p.2) * (coulombShearA μ U V Y lam p).re =
          Real.exp (-lam p) * (-(1 / 2) * μ⁻¹ * Real.cos p.1 * Real.sin p.2 +
            (Real.sin p.1 * Real.sin p.2) * (Sr_re - jr_im)) ∧
      (Real.sin p.1 * Real.sin p.2) * (coulombShearA μ U V Y lam p).im =
          Real.exp (-lam p) * (-(1 / 2) * Real.sin p.1 * Real.cos p.2 +
            (Real.sin p.1 * Real.sin p.2) * (Sr_im + jr_re)) ∧
      (Real.sin p.1 * Real.sin p.2) * (coulombShearC μ U V Y lam p).re =
          Real.exp (lam p) * (-(1 / 2) * μ⁻¹ * Real.cos p.1 * Real.sin p.2 +
            (Real.sin p.1 * Real.sin p.2) * (Sr_re + jr_im)) ∧
      (Real.sin p.1 * Real.sin p.2) * (coulombShearC μ U V Y lam p).im =
          Real.exp (lam p) * ((1 / 2) * Real.sin p.1 * Real.cos p.2 +
            (Real.sin p.1 * Real.sin p.2) * (-Sr_im + jr_re)) := by
  rcases uv_factorized_derivatives_on_open hO hu₀ hv₀
    (fun q hq => (hUVW q hq).1) (fun q hq => (hUVW q hq).2.1) with ⟨_, _, huv_d⟩
  intro p hp
  dsimp only
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hpΩ : p ∈ Ω' := hSub hpD
  have hs1 : Real.sin p.1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have hs2 : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hu_ne : u₀ p ≠ 0 := (hPos_uv p hpΩ).1.ne'
  have hv_ne : v₀ p ≠ 0 := (hPos_uv p hpΩ).2.ne'
  rcases hUVW p hpΩ with ⟨hUp, hVp, hlamp⟩
  rcases huv_d p hpΩ with ⟨hdxU, hdyU, _, hdxV, hdyV, _⟩
  have hlam_ev : lam =ᶠ[𝓝 p] fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hO.mem_nhds hpΩ, fun q hq => (hUVW q hq).2.2⟩
  have hdxlam_eq : dxConformal lam p =
      dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p := by
    unfold dxConformal; exact directional_congr (directions 0) hlam_ev
  have hdylam_eq : dyConformal lam p =
      dyConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p := by
    unfold dyConformal; exact directional_congr (directions 1) hlam_ev
  have hjz_re : (wirtingerTwist μ V Y p).re =
      (1 / 2) * μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p) := by
    unfold wirtingerTwist; rw [dzConformal_ofReal]
    have hdiv (z : ℂ) : z / ((V p : ℂ) ^ 2) = z / (((V p) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv]
    simp only [← Complex.ofReal_inv, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
    linear_combination (1 / 2) * μ⁻¹ * hYx p hp
  have hjz_im : (wirtingerTwist μ V Y p).im = -(1 / 2) * (Real.sin p.2 * jy₀ p) := by
    unfold wirtingerTwist; rw [dzConformal_ofReal]
    have hdiv (z : ℂ) : z / ((V p : ℂ) ^ 2) = z / (((V p) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv]
    simp only [← Complex.ofReal_inv, Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
    linear_combination -(1 / 2) * hYy p hp
  have hL_re : (wirtingerAreaGrad μ U V p).re =
      (1 / 2) * μ⁻¹ * (Real.cos p.1 / Real.sin p.1 + dxConformal u₀ p / u₀ p +
        dxConformal v₀ p / v₀ p) := by
    unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp only [← Complex.ofReal_inv, Complex.add_re, Complex.div_ofReal_re,
      Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hUp, hVp, hdxU, hdxV]
    field_simp [hs1, hs2, hu_ne, hv_ne, hμ]; ring
  have hL_im : (wirtingerAreaGrad μ U V p).im =
      -(1 / 2) * (Real.cos p.2 / Real.sin p.2 + dyConformal u₀ p / u₀ p +
        dyConformal v₀ p / v₀ p) := by
    unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp only [← Complex.ofReal_inv, Complex.add_im, Complex.div_ofReal_im,
      Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hUp, hVp, hdyU, hdyV]
    field_simp [hs1, hs2, hu_ne, hv_ne]; ring
  have hSz_re : (wirtingerRatioGrad μ U V p).re =
      -(1 / 2) * μ⁻¹ * (Real.cos p.1 / Real.sin p.1) +
        (1 / 2) * μ⁻¹ * (dxConformal v₀ p / v₀ p - dxConformal u₀ p / u₀ p) := by
    unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.div_ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hUp, hVp, hdxU, hdxV]
    field_simp [hs1, hs2, hu_ne, hv_ne, hμ]; ring
  have hSz_im : (wirtingerRatioGrad μ U V p).im =
      -(1 / 2) * (Real.cos p.2 / Real.sin p.2) -
        (1 / 2) * (dyConformal v₀ p / v₀ p - dyConformal u₀ p / u₀ p) := by
    unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp only [← Complex.ofReal_inv, Complex.sub_im, Complex.div_ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hUp, hVp, hdyU, hdyV]
    field_simp [hs1, hs2, hu_ne, hv_ne]; ring
  unfold coulombFrameDefectT1 coulombFrameDefectT2 coulombBoostDrift
    coulombShearA coulombShearC coulombCotCancelX coulombCotCancelY coulombCotTermX
  rw [dzConformal_ofReal, dbarConformal_ofReal, dzConformal_ofReal, hdxlam_eq, hdylam_eq]
  simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.re_ofNat, Complex.im_ofNat, hL_re, hL_im, hSz_re, hSz_im, hjz_re, hjz_im]
  rw [← hlamp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hs1, hμ]; ring
  · field_simp [hs2, hμ]; ring
  · field_simp [hs1, hμ]; ring
  · field_simp [hs2, hμ]; ring
  · field_simp [hs1, hμ]; ring
  · field_simp [hs2]; ring
  · field_simp [hs1, hμ]; ring
  · field_simp [hs2]; ring

private theorem lin_comb_sin_and_grad_bound
    {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {F g₁ g₂ h B : OrbitPlane → ℝ} {s : ℝ}
    (hs : s ^ 2 = 1)
    (hg₁_c1 : ContDiffOn ℝ 1 g₁ Ω')
    (hlam₀_c2 : ContDiffOn ℝ 2 h Ω')
    (hB_c1 : ContDiffOn ℝ 1 B Ω')
    {C₁ C₂ : ℝ} (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hg₁_bd : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, |g₁ p| ≤ C₁ * (Real.sin p.1 * Real.sin p.2))
    (hg₂_bd : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |g₂ p| ≤ C₂ * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal g₂ p| ≤ C₂ ∧ |dyConformal g₂ p| ≤ C₂)
    (hg₂_diff : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, DifferentiableAt ℝ g₂ p)
    (hF_eq : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      F p = g₁ p + g₂ p - (Real.exp (s * (Real.sin p.1 * Real.sin p.2 * h p)) - 1) * B p) :
    ∃ C ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |F p| ≤ C * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal F p| ≤ C ∧ |dyConformal F p| ≤ C := by
  let lam_fn : OrbitPlane → ℝ := fun q => Real.sin q.1 * Real.sin q.2 * h q
  let rem_fn : OrbitPlane → ℝ := fun q => (Real.exp (s * lam_fn q) - 1) * B q
  have hlam_c1 : ContDiffOn ℝ 1 lam_fn Ω' :=
    ((((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul (hlam₀_c2.of_le (by norm_num)))
  have hrem_c1 : ContDiffOn ℝ 1 rem_fn Ω' :=
    ((Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hlam_c1)).sub contDiffOn_const).mul hB_c1
  rcases exists_grad_bound_on_orbitRect hO hSub hg₁_c1 with ⟨M_g₁, hMg₁_nn, hMg₁⟩
  rcases exists_grad_bound_on_orbitRect hO hSub hrem_c1 with ⟨M_rem, hMrem_nn, hMrem⟩
  rcases exists_nonneg_bound_on_orbitRect (hlam_c1.continuousOn.mono hSub) with ⟨M_lam, _, hMlam⟩
  rcases exists_nonneg_bound_on_orbitRect ((hlam₀_c2.continuousOn).mono hSub) with ⟨M_h, hMh_nn, hMh⟩
  rcases exists_nonneg_bound_on_orbitRect (hB_c1.continuousOn.mono hSub) with ⟨M_B, hMB_nn, hMB⟩
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs]; norm_num
    nlinarith [abs_nonneg s]
  refine ⟨C₁ + C₂ + Real.exp M_lam * M_h * M_B + M_g₁ + M_rem, by positivity, fun p hp => ?_⟩
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hpΩ : p ∈ Ω' := hSub hpD
  have hs_pos : 0 < Real.sin p.1 * Real.sin p.2 :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
  have hexp_bd : |Real.exp (s * lam_fn p) - 1| ≤
      Real.exp M_lam * M_h * (Real.sin p.1 * Real.sin p.2) := by
    have h1 := abs_exp_sub_one_le (s * lam_fn p)
    have habs_sl : |s * lam_fn p| = |lam_fn p| := by rw [abs_mul, habs_s, one_mul]
    rw [habs_sl] at h1
    have he_le : Real.exp |lam_fn p| ≤ Real.exp M_lam := Real.exp_le_exp.mpr (hMlam p hpD)
    have hl_le : |lam_fn p| ≤ M_h * (Real.sin p.1 * Real.sin p.2) := by
      dsimp only [lam_fn]
      rw [abs_mul, abs_of_pos hs_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMh p hpD) hs_pos.le
    calc
      |Real.exp (s * lam_fn p) - 1| ≤ Real.exp |lam_fn p| * |lam_fn p| := h1
      _ ≤ Real.exp M_lam * (M_h * (Real.sin p.1 * Real.sin p.2)) :=
          mul_le_mul he_le hl_le (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp M_lam * M_h * (Real.sin p.1 * Real.sin p.2) := by ring
  have hrem_val : |rem_fn p| ≤ Real.exp M_lam * M_h * M_B * (Real.sin p.1 * Real.sin p.2) := by
    dsimp only [rem_fn]
    rw [abs_mul]
    have hm := mul_le_mul hexp_bd (hMB p hpD) (abs_nonneg _) (by positivity)
    linarith
  have hval : |F p| ≤
      (C₁ + C₂ + Real.exp M_lam * M_h * M_B + M_g₁ + M_rem) *
        (Real.sin p.1 * Real.sin p.2) := by
    rw [hF_eq p hp]
    change |(g₁ p + g₂ p) - rem_fn p| ≤ _
    have ht1 := abs_sub (g₁ p + g₂ p) (rem_fn p)
    have ht2 := abs_add_le (g₁ p) (g₂ p)
    have hb1 := hg₁_bd p hpD
    have hb2 := (hg₂_bd p hp).1
    nlinarith [hs_pos.le]
  have hev : F =ᶠ[𝓝 p] fun q => (g₁ q + g₂ q) - rem_fn q := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using hF_eq q hq
  have hg₁_d : DifferentiableAt ℝ g₁ p :=
    (hg₁_c1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hrem_d : DifferentiableAt ℝ rem_fn p :=
    (hrem_c1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hg₂_d := hg₂_diff p hp
  have hdx : |dxConformal F p| ≤ C₁ + C₂ + Real.exp M_lam * M_h * M_B + M_g₁ + M_rem := by
    unfold dxConformal
    rw [directional_congr (directions 0) hev,
      directional_sub_real (directions 0) (hg₁_d.fun_add hg₂_d) hrem_d,
      directional_add_real (directions 0) hg₁_d hg₂_d]
    change |(dxConformal g₁ p + dxConformal g₂ p) - dxConformal rem_fn p| ≤ _
    have ht1 := abs_sub (dxConformal g₁ p + dxConformal g₂ p) (dxConformal rem_fn p)
    have ht2 := abs_add_le (dxConformal g₁ p) (dxConformal g₂ p)
    linarith [(hMg₁ p hpD).1, (hg₂_bd p hp).2.1, (hMrem p hpD).1,
      mul_nonneg (mul_nonneg (Real.exp_pos M_lam).le hMh_nn) hMB_nn]
  have hdy : |dyConformal F p| ≤ C₁ + C₂ + Real.exp M_lam * M_h * M_B + M_g₁ + M_rem := by
    unfold dyConformal
    rw [directional_congr (directions 1) hev,
      directional_sub_real (directions 1) (hg₁_d.fun_add hg₂_d) hrem_d,
      directional_add_real (directions 1) hg₁_d hg₂_d]
    change |(dyConformal g₁ p + dyConformal g₂ p) - dyConformal rem_fn p| ≤ _
    have ht1 := abs_sub (dyConformal g₁ p + dyConformal g₂ p) (dyConformal rem_fn p)
    have ht2 := abs_add_le (dyConformal g₁ p) (dyConformal g₂ p)
    linarith [(hMg₁ p hpD).2, (hg₂_bd p hp).2.2, (hMrem p hpD).2,
      mul_nonneg (mul_nonneg (Real.exp_pos M_lam).le hMh_nn) hMB_nn]
  exact ⟨hval, hdx, hdy⟩

private theorem coulombCotCancel_differentiableAt
    {s : ℝ} {Ω' : Set OrbitPlane} (hO : IsOpen Ω')
    (hSub : orbitRect 0 Real.pi 0 Real.pi ⊆ Ω')
    {lam₀ : OrbitPlane → ℝ} (hlam₀ : ContDiffOn ℝ 2 lam₀ Ω') :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      DifferentiableAt ℝ (coulombCotCancelX s lam₀) p ∧
      DifferentiableAt ℝ (coulombCotCancelY s lam₀) p := by
  have hlam2 : ContDiffOn ℝ 2 (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q) Ω' :=
    (((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀
  have hdxlam1 : ContDiffOn ℝ 1
      (dxConformal (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q)) Ω' :=
    contDiffOn_dxConformal (k := 1) hO hlam2
  have hdylam1 : ContDiffOn ℝ 1
      (dyConformal (fun q : OrbitPlane => Real.sin q.1 * Real.sin q.2 * lam₀ q)) Ω' :=
    contDiffOn_dyConformal (k := 1) hO hlam2
  intro p hp
  have hpΩ : p ∈ Ω' := hSub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hs1 : Real.sin p.1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have hs2 : 2 * Real.sin p.2 ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have htermX := (coulombCotTermX_dx_dy_eq s hO hlam₀ hpΩ hs1).1
  have hdx_d : DifferentiableAt ℝ
      (dxConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p :=
    (hdxlam1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hdy_d : DifferentiableAt ℝ
      (dyConformal (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q)) p :=
    (hdylam1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hlam_d : DifferentiableAt ℝ
      (fun q => Real.sin q.1 * Real.sin q.2 * lam₀ q) p :=
    (hlam2.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by norm_num)
  have hnumY_d : DifferentiableAt ℝ
      (fun q => (Real.exp (s * (Real.sin q.1 * Real.sin q.2 * lam₀ q)) - 1) * Real.cos q.2) p :=
    (((Real.differentiable_exp.differentiableAt.comp p
        ((differentiableAt_const s).fun_mul hlam_d)).fun_sub
      (differentiableAt_const 1)).fun_mul
      ((Real.differentiable_cos.comp differentiable_snd) p))
  have hdenY_d : DifferentiableAt ℝ (fun q : OrbitPlane => 2 * Real.sin q.2) p :=
    (differentiableAt_const 2).fun_mul ((Real.differentiable_sin.comp differentiable_snd) p)
  refine ⟨?_, ?_⟩
  · unfold coulombCotCancelX
    exact ((differentiableAt_const (-(s / 2))).fun_mul hdx_d).fun_add htermX
  · unfold coulombCotCancelY
    simp_rw [div_eq_mul_inv]
    exact ((differentiableAt_const (-(s / 2))).fun_mul hdy_d).fun_add
      (hnumY_d.fun_mul ((hasDerivAt_inv hs2).comp_hasFDerivAt p hdenY_d.hasFDerivAt).differentiableAt)

/-- **Uniform Boundary `O(sin x · sin y)` Decay and First-Derivative Boundedness of `(T₁, T₂)`**:
For every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`, the concrete frame defects
`T₁ = coulombFrameDefectT1 μ U V a Y lam` and `T₂ = coulombFrameDefectT2 μ U V a Y lam` vanish
like `O(sin x · sin y)` up to all four horizons/axes and corners while `dxConformal`/`dyConformal`
of `T₁, T₂` and `(sin x · sin y) · A, (sin x · sin y) · C` remain uniformly bounded on `(0, π)²`. -/
theorem smoothTwoHorizon_T1_T2_sin_decay_and_grad_bounds
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ∃ C_T ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let A := coulombShearA μ U V Y lam
      let C := coulombShearC μ U V Y lam
      (|(T₁ p).re| ≤ C_T * (Real.sin p.1 * Real.sin p.2) ∧
       |(T₁ p).im| ≤ C_T * (Real.sin p.1 * Real.sin p.2) ∧
       |(T₂ p).re| ≤ C_T * (Real.sin p.1 * Real.sin p.2) ∧
       |(T₂ p).im| ≤ C_T * (Real.sin p.1 * Real.sin p.2)) ∧
      (|dxConformal (fun q => (T₁ q).re) p| ≤ C_T ∧
       |dyConformal (fun q => (T₁ q).re) p| ≤ C_T ∧
       |dxConformal (fun q => (T₁ q).im) p| ≤ C_T ∧
       |dyConformal (fun q => (T₁ q).im) p| ≤ C_T ∧
       |dxConformal (fun q => (T₂ q).re) p| ≤ C_T ∧
       |dyConformal (fun q => (T₂ q).re) p| ≤ C_T ∧
       |dxConformal (fun q => (T₂ q).im) p| ≤ C_T ∧
       |dyConformal (fun q => (T₂ q).im) p| ≤ C_T) ∧
      ((Real.sin p.1 * Real.sin p.2) * |(A p).re| ≤ C_T ∧
       (Real.sin p.1 * Real.sin p.2) * |(A p).im| ≤ C_T ∧
       (Real.sin p.1 * Real.sin p.2) * |(C p).re| ≤ C_T ∧
       (Real.sin p.1 * Real.sin p.2) * |(C p).im| ≤ C_T) := by
  have hμ : μ ≠ 0 := hS.1
  rcases smoothTwoHorizon_virasoro_zerothLaw_and_axisRatio hS with
    ⟨Ω_pos, u₀, v₀, lam₀, jx₀, jy₀, C_f,
      hO_pos, hSub_pos, hu₀3, hv₀3, ha3, hlam₀3, hjx₀1, hjy₀1,
      hPos_uv, hUVW, hYxy, _hf₂_x0, _hf₁_y0, hCf_nn, hCf_bd⟩
  have hdecomp := smoothTwoHorizon_T1_T2_re_im_decomp (a := a) hμ hO_pos hSub_pos hu₀3 hv₀3
    hPos_uv hUVW (fun p hp => (hYxy p hp).1) (fun p hp => (hYxy p hp).2)
  have hu₀2 : ContDiffOn ℝ 2 u₀ Ω_pos := hu₀3.of_le (by norm_num)
  have hv₀2 : ContDiffOn ℝ 2 v₀ Ω_pos := hv₀3.of_le (by norm_num)
  have ha2 : ContDiffOn ℝ 2 a Ω_pos := ha3.of_le (by norm_num)
  have hlam₀2 : ContDiffOn ℝ 2 lam₀ Ω_pos := hlam₀3.of_le (by norm_num)
  have hu_ne : ∀ q ∈ Ω_pos, u₀ q ≠ 0 := fun q hq => (hPos_uv q hq).1.ne'
  have hv_ne : ∀ q ∈ Ω_pos, v₀ q ≠ 0 := fun q hq => (hPos_uv q hq).2.ne'
  have hs1_c1 : ContDiffOn ℝ 1 (fun q : OrbitPlane => Real.sin q.1) Ω_pos :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hs2_c1 : ContDiffOn ℝ 1 (fun q : OrbitPlane => Real.sin q.2) Ω_pos :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  let f₁ : OrbitPlane → ℝ := fun q => dxConformal a q - dxConformal v₀ q / v₀ q
  let f₂ : OrbitPlane → ℝ := fun q => dyConformal a q - dyConformal u₀ q / u₀ q
  let Sr_re : OrbitPlane → ℝ :=
    fun q => (1 / 2) * μ⁻¹ * (dxConformal v₀ q / v₀ q - dxConformal u₀ q / u₀ q)
  let Sr_im : OrbitPlane → ℝ :=
    fun q => -(1 / 2) * (dyConformal v₀ q / v₀ q - dyConformal u₀ q / u₀ q)
  let jr_re : OrbitPlane → ℝ := fun q => (1 / 2) * μ⁻¹ * (Real.sin q.1 * Real.sin q.2 * jx₀ q)
  let jr_im : OrbitPlane → ℝ := fun q => -(1 / 2) * (Real.sin q.2 * jy₀ q)
  have hf₁_c1 : ContDiffOn ℝ 1 f₁ Ω_pos :=
    (contDiffOn_dxConformal (k := 1) hO_pos ha2).sub
      ((contDiffOn_dxConformal (k := 1) hO_pos hv₀2).div (hv₀2.of_le (by norm_num)) hv_ne)
  have hf₂_c1 : ContDiffOn ℝ 1 f₂ Ω_pos :=
    (contDiffOn_dyConformal (k := 1) hO_pos ha2).sub
      ((contDiffOn_dyConformal (k := 1) hO_pos hu₀2).div (hu₀2.of_le (by norm_num)) hu_ne)
  have hSr_re_c1 : ContDiffOn ℝ 1 Sr_re Ω_pos :=
    contDiffOn_const.mul
      (((contDiffOn_dxConformal (k := 1) hO_pos hv₀2).div (hv₀2.of_le (by norm_num)) hv_ne).sub
        ((contDiffOn_dxConformal (k := 1) hO_pos hu₀2).div (hu₀2.of_le (by norm_num)) hu_ne))
  have hSr_im_c1 : ContDiffOn ℝ 1 Sr_im Ω_pos :=
    contDiffOn_const.mul
      (((contDiffOn_dyConformal (k := 1) hO_pos hv₀2).div (hv₀2.of_le (by norm_num)) hv_ne).sub
        ((contDiffOn_dyConformal (k := 1) hO_pos hu₀2).div (hu₀2.of_le (by norm_num)) hu_ne))
  have hjr_re_c1 : ContDiffOn ℝ 1 jr_re Ω_pos :=
    contDiffOn_const.mul ((hs1_c1.mul hs2_c1).mul hjx₀1)
  have hjr_im_c1 : ContDiffOn ℝ 1 jr_im Ω_pos :=
    contDiffOn_const.mul (hs2_c1.mul hjy₀1)
  rcases exists_nonneg_bound_on_orbitRect (hjx₀1.continuousOn.mono hSub_pos) with
    ⟨M_jx, hMjx_nn, hMjx⟩
  rcases coulombCotCancelX_value_and_deriv_bounds (s := -1) (by norm_num) hO_pos hSub_pos hlam₀2 with
    ⟨CX_m, hCXm_nn, hCXm⟩
  rcases coulombCotCancelX_value_and_deriv_bounds (s := 1) (by norm_num) hO_pos hSub_pos hlam₀2 with
    ⟨CX_p, hCXp_nn, hCXp⟩
  rcases coulombCotCancelY_value_and_deriv_bounds (s := -1) (by norm_num) hO_pos hSub_pos hlam₀2 with
    ⟨CY_m, hCYm_nn, hCYm⟩
  rcases coulombCotCancelY_value_and_deriv_bounds (s := 1) (by norm_num) hO_pos hSub_pos hlam₀2 with
    ⟨CY_p, hCYp_nn, hCYp⟩
  have hdiff_m := coulombCotCancel_differentiableAt (s := -1) hO_pos hSub_pos hlam₀2
  have hdiff_p := coulombCotCancel_differentiableAt (s := 1) hO_pos hSub_pos hlam₀2
  have hg₁_T1re_bd : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
      |μ⁻¹ * f₁ p| ≤ (|μ⁻¹| * C_f) * (Real.sin p.1 * Real.sin p.2) := by
    intro p hp; rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCf_bd p hp).1 (abs_nonneg _)
  have hg₂_T1re_bd : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |μ⁻¹ * coulombCotCancelX (-1) lam₀ p| ≤ (|μ⁻¹| * CX_m) * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal (fun q => μ⁻¹ * coulombCotCancelX (-1) lam₀ q) p| ≤ |μ⁻¹| * CX_m ∧
      |dyConformal (fun q => μ⁻¹ * coulombCotCancelX (-1) lam₀ q) p| ≤ |μ⁻¹| * CX_m := by
    intro p hp
    have hd := (hdiff_m p hp).1
    refine ⟨by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hCXm p hp).1 (abs_nonneg _),
      ?_, ?_⟩
    · unfold dxConformal
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCXm p hp).2.1 (abs_nonneg _)
    · unfold dyConformal
      rw [directional_mul_real (directions 1) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCXm p hp).2.2 (abs_nonneg _)
  have hg₂_T2re_bd : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |μ⁻¹ * coulombCotCancelX 1 lam₀ p| ≤ (|μ⁻¹| * CX_p) * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal (fun q => μ⁻¹ * coulombCotCancelX 1 lam₀ q) p| ≤ |μ⁻¹| * CX_p ∧
      |dyConformal (fun q => μ⁻¹ * coulombCotCancelX 1 lam₀ q) p| ≤ |μ⁻¹| * CX_p := by
    intro p hp
    have hd := (hdiff_p p hp).1
    refine ⟨by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hCXp p hp).1 (abs_nonneg _),
      ?_, ?_⟩
    · unfold dxConformal
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCXp p hp).2.1 (abs_nonneg _)
    · unfold dyConformal
      rw [directional_mul_real (directions 1) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCXp p hp).2.2 (abs_nonneg _)
  have hg₁_T1im_bd : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
      |f₂ p - μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)| ≤
        (C_f + |μ⁻¹| * M_jx) * (Real.sin p.1 * Real.sin p.2) := by
    intro p hp
    have hs_nn : 0 ≤ Real.sin p.1 * Real.sin p.2 :=
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2)
        (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
    have ht := abs_sub (f₂ p) (μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p))
    rw [abs_mul, abs_mul, abs_of_nonneg hs_nn] at ht
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMjx p hp) hs_nn) (abs_nonneg μ⁻¹)
    have hb := (hCf_bd p hp).2
    nlinarith
  have hg₁_T2im_bd : ∀ p ∈ orbitRect 0 Real.pi 0 Real.pi,
      |-f₂ p - μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)| ≤
        (C_f + |μ⁻¹| * M_jx) * (Real.sin p.1 * Real.sin p.2) := by
    intro p hp
    have hs_nn : 0 ≤ Real.sin p.1 * Real.sin p.2 :=
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2)
        (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
    have ht := abs_sub (-f₂ p) (μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p))
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs_nn] at ht
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMjx p hp) hs_nn) (abs_nonneg μ⁻¹)
    have hb := (hCf_bd p hp).2
    nlinarith
  have hg₂_T2im_bd : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      |-coulombCotCancelY 1 lam₀ p| ≤ CY_p * (Real.sin p.1 * Real.sin p.2) ∧
      |dxConformal (fun q => -coulombCotCancelY 1 lam₀ q) p| ≤ CY_p ∧
      |dyConformal (fun q => -coulombCotCancelY 1 lam₀ q) p| ≤ CY_p := by
    intro p hp
    have hd := (hdiff_p p hp).2
    have hneg_eq : (fun q => -coulombCotCancelY 1 lam₀ q) =
        fun q => (-1 : ℝ) * coulombCotCancelY 1 lam₀ q := funext fun _ => by ring
    refine ⟨by rw [abs_neg]; exact (hCYp p hp).1, ?_, ?_⟩
    · rw [hneg_eq]; unfold dxConformal
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul, abs_neg, abs_one, one_mul]
      exact (hCYp p hp).2.1
    · rw [hneg_eq]; unfold dyConformal
      rw [directional_mul_real (directions 1) (differentiableAt_const _) hd,
        directional_const, zero_mul, zero_add, abs_mul, abs_neg, abs_one, one_mul]
      exact (hCYp p hp).2.2
  rcases lin_comb_sin_and_grad_bound
    (F := fun q => (coulombFrameDefectT1 μ U V a Y lam q).re)
    hO_pos hSub_pos (s := -1) (by norm_num)
    (contDiffOn_const.mul hf₁_c1) hlam₀2 (hSr_re_c1.sub hjr_im_c1)
    (mul_nonneg (abs_nonneg _) hCf_nn) (mul_nonneg (abs_nonneg _) hCXm_nn)
    hg₁_T1re_bd hg₂_T1re_bd
    (fun p hp => (differentiableAt_const _).fun_mul (hdiff_m p hp).1)
    (fun p hp => by
      have hd := (hdecomp p hp).1
      have hlp := (hUVW p (hSub_pos ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)).2.2
      rw [hd, hlp]; dsimp only [f₁, Sr_re, jr_im]; simp only [neg_one_mul]) with ⟨C_1r, hC1r_nn, hC1r⟩
  rcases lin_comb_sin_and_grad_bound
    (F := fun q => (coulombFrameDefectT1 μ U V a Y lam q).im)
    hO_pos hSub_pos (s := -1) (by norm_num)
    (hf₂_c1.sub (contDiffOn_const.mul ((hs1_c1.mul hs2_c1).mul hjx₀1)))
    hlam₀2 (hSr_im_c1.add hjr_re_c1)
    (by positivity) hCYm_nn
    hg₁_T1im_bd hCYm
    (fun p hp => (hdiff_m p hp).2)
    (fun p hp => by
      have hd := (hdecomp p hp).2.1
      have hlp := (hUVW p (hSub_pos ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)).2.2
      rw [hd, hlp]; dsimp only [f₂, Sr_im, jr_re]; simp only [neg_one_mul]) with ⟨C_1i, hC1i_nn, hC1i⟩
  rcases lin_comb_sin_and_grad_bound
    (F := fun q => (coulombFrameDefectT2 μ U V a Y lam q).re)
    hO_pos hSub_pos (s := 1) (by norm_num)
    (contDiffOn_const.mul hf₁_c1) hlam₀2 (hSr_re_c1.add hjr_im_c1)
    (mul_nonneg (abs_nonneg _) hCf_nn) (mul_nonneg (abs_nonneg _) hCXp_nn)
    hg₁_T1re_bd hg₂_T2re_bd
    (fun p hp => (differentiableAt_const _).fun_mul (hdiff_p p hp).1)
    (fun p hp => by
      have hd := (hdecomp p hp).2.2.1
      have hlp := (hUVW p (hSub_pos ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)).2.2
      rw [hd, hlp]; dsimp only [f₁, Sr_re, jr_im]; simp only [one_mul]) with ⟨C_2r, hC2r_nn, hC2r⟩
  rcases lin_comb_sin_and_grad_bound
    (F := fun q => (coulombFrameDefectT2 μ U V a Y lam q).im)
    hO_pos hSub_pos (s := 1) (by norm_num)
    (hf₂_c1.neg.sub (contDiffOn_const.mul ((hs1_c1.mul hs2_c1).mul hjx₀1)))
    hlam₀2 (hSr_im_c1.neg.add hjr_re_c1)
    (by positivity) hCYp_nn
    hg₁_T2im_bd hg₂_T2im_bd
    (fun p hp => (hdiff_p p hp).2.neg)
    (fun p hp => by
      have hd := (hdecomp p hp).2.2.2.1
      have hlp := (hUVW p (hSub_pos ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)).2.2
      rw [hd, hlp]; dsimp only [f₂, Sr_im, jr_re]; simp only [one_mul]; ring) with ⟨C_2i, hC2i_nn, hC2i⟩
  -- Also bound (sin x sin y) * |A.re/im| and (sin x sin y) * |C.re/im| via continuous functions on [0, π]²:
  have hlam_cont : ContinuousOn lam (orbitRect 0 Real.pi 0 Real.pi) :=
    ((((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
      hlam₀2.continuousOn).congr (fun q hq => (hUVW q hq).2.2)).mono hSub_pos
  have hc1D : ContinuousOn (fun q : OrbitPlane => Real.cos q.1) (orbitRect 0 Real.pi 0 Real.pi) :=
    (Real.continuous_cos.comp continuous_fst).continuousOn
  have hc2D : ContinuousOn (fun q : OrbitPlane => Real.cos q.2) (orbitRect 0 Real.pi 0 Real.pi) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hs1D : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) (orbitRect 0 Real.pi 0 Real.pi) :=
    (Real.continuous_sin.comp continuous_fst).continuousOn
  have hs2D : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) (orbitRect 0 Real.pi 0 Real.pi) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  let gAr : OrbitPlane → ℝ := fun q => Real.exp (-lam q) *
    (-(1 / 2) * μ⁻¹ * Real.cos q.1 * Real.sin q.2 + (Real.sin q.1 * Real.sin q.2) * (Sr_re q - jr_im q))
  let gAi : OrbitPlane → ℝ := fun q => Real.exp (-lam q) *
    (-(1 / 2) * Real.sin q.1 * Real.cos q.2 + (Real.sin q.1 * Real.sin q.2) * (Sr_im q + jr_re q))
  let gCr : OrbitPlane → ℝ := fun q => Real.exp (lam q) *
    (-(1 / 2) * μ⁻¹ * Real.cos q.1 * Real.sin q.2 + (Real.sin q.1 * Real.sin q.2) * (Sr_re q + jr_im q))
  let gCi : OrbitPlane → ℝ := fun q => Real.exp (lam q) *
    ((1 / 2) * Real.sin q.1 * Real.cos q.2 + (Real.sin q.1 * Real.sin q.2) * (-Sr_im q + jr_re q))
  rcases exists_nonneg_bound_on_orbitRect (g := gAr)
    ((Real.continuous_exp.comp_continuousOn hlam_cont.neg).mul
      (((continuousOn_const.mul hc1D).mul hs2D).add
        ((hs1D.mul hs2D).mul ((hSr_re_c1.sub hjr_im_c1).continuousOn.mono hSub_pos)))) with
    ⟨MA_r, hMAr_nn, hMAr⟩
  rcases exists_nonneg_bound_on_orbitRect (g := gAi)
    ((Real.continuous_exp.comp_continuousOn hlam_cont.neg).mul
      (((continuousOn_const.mul hs1D).mul hc2D).add
        ((hs1D.mul hs2D).mul ((hSr_im_c1.add hjr_re_c1).continuousOn.mono hSub_pos)))) with
    ⟨MA_i, hMAi_nn, hMAi⟩
  rcases exists_nonneg_bound_on_orbitRect (g := gCr)
    ((Real.continuous_exp.comp_continuousOn hlam_cont).mul
      (((continuousOn_const.mul hc1D).mul hs2D).add
        ((hs1D.mul hs2D).mul ((hSr_re_c1.add hjr_im_c1).continuousOn.mono hSub_pos)))) with
    ⟨MC_r, hMCr_nn, hMCr⟩
  rcases exists_nonneg_bound_on_orbitRect (g := gCi)
    ((Real.continuous_exp.comp_continuousOn hlam_cont).mul
      (((continuousOn_const.mul hs1D).mul hc2D).add
        ((hs1D.mul hs2D).mul ((hSr_im_c1.neg.add hjr_re_c1).continuousOn.mono hSub_pos)))) with
    ⟨MC_i, hMCi_nn, hMCi⟩
  obtain ⟨C_T, hCT_def⟩ : ∃ x : ℝ,
      x = C_1r + C_1i + C_2r + C_2i + MA_r + MA_i + MC_r + MC_i := ⟨_, rfl⟩
  have hCT_nn : 0 ≤ C_T := by rw [hCT_def]; positivity
  refine ⟨C_T, hCT_nn, fun p hp => ?_⟩
  dsimp only
  have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hs_pos : 0 < Real.sin p.1 * Real.sin p.2 :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
  have h1r := hC1r p hp
  have h1i := hC1i p hp
  have h2r := hC2r p hp
  have h2i := hC2i p hp
  have hd := hdecomp p hp
  have hAr : (Real.sin p.1 * Real.sin p.2) * |(coulombShearA μ U V Y lam p).re| ≤ MA_r := by
    rw [← abs_of_pos hs_pos, ← abs_mul, hd.2.2.2.2.1]
    exact hMAr p hpD
  have hAi : (Real.sin p.1 * Real.sin p.2) * |(coulombShearA μ U V Y lam p).im| ≤ MA_i := by
    rw [← abs_of_pos hs_pos, ← abs_mul, hd.2.2.2.2.2.1]
    exact hMAi p hpD
  have hCr : (Real.sin p.1 * Real.sin p.2) * |(coulombShearC μ U V Y lam p).re| ≤ MC_r := by
    rw [← abs_of_pos hs_pos, ← abs_mul, hd.2.2.2.2.2.2.1]
    exact hMCr p hpD
  have hCi : (Real.sin p.1 * Real.sin p.2) * |(coulombShearC μ U V Y lam p).im| ≤ MC_i := by
    rw [← abs_of_pos hs_pos, ← abs_mul, hd.2.2.2.2.2.2.2]
    exact hMCi p hpD
  refine ⟨⟨h1r.1.trans (mul_le_mul_of_nonneg_right (by rw [hCT_def]; linarith) hs_pos.le),
           h1i.1.trans (mul_le_mul_of_nonneg_right (by rw [hCT_def]; linarith) hs_pos.le),
           h2r.1.trans (mul_le_mul_of_nonneg_right (by rw [hCT_def]; linarith) hs_pos.le),
           h2i.1.trans (mul_le_mul_of_nonneg_right (by rw [hCT_def]; linarith) hs_pos.le)⟩,
          ⟨h1r.2.1.trans (by rw [hCT_def]; linarith),
           h1r.2.2.trans (by rw [hCT_def]; linarith),
           h1i.2.1.trans (by rw [hCT_def]; linarith),
           h1i.2.2.trans (by rw [hCT_def]; linarith),
           h2r.2.1.trans (by rw [hCT_def]; linarith),
           h2r.2.2.trans (by rw [hCT_def]; linarith),
           h2i.2.1.trans (by rw [hCT_def]; linarith),
           h2i.2.2.trans (by rw [hCT_def]; linarith)⟩,
          ⟨hAr.trans (by rw [hCT_def]; linarith),
           hAi.trans (by rw [hCT_def]; linarith),
           hCr.trans (by rw [hCT_def]; linarith),
           hCi.trans (by rw [hCT_def]; linarith)⟩⟩

private theorem complex_re_im_mul_bound
    {z w : ℂ} {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hz : |z.re| ≤ A ∧ |z.im| ≤ A) (hw : |w.re| ≤ B ∧ |w.im| ≤ B) :
    |(z * w).re| ≤ 2 * A * B ∧ |(z * w).im| ≤ 2 * A * B := by
  have hr : |(z * w).re| ≤ |z.re| * |w.re| + |z.im| * |w.im| := by
    rw [Complex.mul_re]
    have h := abs_sub (z.re * w.re) (z.im * w.im)
    rw [abs_mul, abs_mul] at h; exact h
  have hi : |(z * w).im| ≤ |z.re| * |w.im| + |z.im| * |w.re| := by
    rw [Complex.mul_im]
    have h := abs_add_le (z.re * w.im) (z.im * w.re)
    rw [abs_mul, abs_mul] at h; exact h
  have h1 : |z.re| * |w.re| ≤ A * B := mul_le_mul hz.1 hw.1 (abs_nonneg _) hA
  have h2 : |z.im| * |w.im| ≤ A * B := mul_le_mul hz.2 hw.2 (abs_nonneg _) hA
  have h3 : |z.re| * |w.im| ≤ A * B := mul_le_mul hz.1 hw.2 (abs_nonneg _) hA
  have h4 : |z.im| * |w.re| ≤ A * B := mul_le_mul hz.2 hw.1 (abs_nonneg _) hA
  exact ⟨by linarith, by linarith⟩

private theorem dz_dbar_component_bounds_of_dx_dy
    {μ C_T : ℝ} (hCT_nn : 0 ≤ C_T) {T : OrbitPlane → ℂ} {p : OrbitPlane}
    (hdx_r : |dxConformal (fun q => (T q).re) p| ≤ C_T)
    (hdy_r : |dyConformal (fun q => (T q).re) p| ≤ C_T)
    (hdx_i : |dxConformal (fun q => (T q).im) p| ≤ C_T)
    (hdy_i : |dyConformal (fun q => (T q).im) p| ≤ C_T) :
    let K := (|μ⁻¹| + 1) * C_T
    (|(dzConformal μ T p).re| ≤ K ∧ |(dzConformal μ T p).im| ≤ K) ∧
    (|(dbarConformal μ T p).re| ≤ K ∧ |(dbarConformal μ T p).im| ≤ K) ∧
    (|(dzConformal μ (fun q => starRingEnd ℂ (T q)) p).re| ≤ K ∧
     |(dzConformal μ (fun q => starRingEnd ℂ (T q)) p).im| ≤ K) := by
  dsimp only
  have hK_expand : (|μ⁻¹| + 1) * C_T = |μ⁻¹| * C_T + C_T := by ring
  have hμC_nn : 0 ≤ |μ⁻¹| * C_T := mul_nonneg (abs_nonneg _) hCT_nn
  have h1 : |μ⁻¹ * dxConformal (fun q => (T q).re) p| ≤ |μ⁻¹| * C_T := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_r (abs_nonneg _)
  have h2 : |μ⁻¹ * dxConformal (fun q => (T q).im) p| ≤ |μ⁻¹| * C_T := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_i (abs_nonneg _)
  have hconj_eq : dzConformal μ (fun q => starRingEnd ℂ (T q)) p =
      starRingEnd ℂ (dbarConformal μ T p) := by
    have h0 := congrArg (starRingEnd ℂ) (dbarConformal_conj μ (fun q => starRingEnd ℂ (T q)) p)
    have hfn : (fun q => starRingEnd ℂ (starRingEnd ℂ (T q))) = T :=
      funext fun q => starRingEnd_self_apply (T q)
    simpa [hfn] using h0.symm
  rw [hconj_eq, Complex.conj_re, Complex.conj_im, abs_neg]
  rw [dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im]
  have ht1 := abs_add_le (μ⁻¹ * dxConformal (fun q => (T q).re) p)
    (dyConformal (fun q => (T q).im) p)
  have ht2 := abs_sub (μ⁻¹ * dxConformal (fun q => (T q).im) p)
    (dyConformal (fun q => (T q).re) p)
  have ht3 := abs_sub (μ⁻¹ * dxConformal (fun q => (T q).re) p)
    (dyConformal (fun q => (T q).im) p)
  have ht4 := abs_add_le (μ⁻¹ * dxConformal (fun q => (T q).im) p)
    (dyConformal (fun q => (T q).re) p)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem smoothTwoHorizon_interior_regularity_bundle
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
    let ρ := fun q => U q * V q
    ContDiffOn ℝ 3 U S ∧ ContDiffOn ℝ 3 V S ∧ ContDiffOn ℝ 3 a S ∧
    ContDiffOn ℝ 3 Y S ∧ ContDiffOn ℝ 3 lam S ∧
    (∀ p ∈ S, 0 < U p ∧ 0 < V p ∧ 0 < ρ p) ∧
    ContDiffOn ℝ 2 (fun q => Real.sqrt (ρ q)) S ∧
    (∀ p ∈ S,
      dzConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * wirtingerAreaGrad μ U V p ∧
      dbarConformal μ (fun q => (ρ q : ℂ)) p =
        (ρ p : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p)) := by
  dsimp only
  let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
  have hO_S : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  rcases hS with ⟨_hμ, _hΛ, Ω, u₀, v₀, lam₀, _jx₀, _jy₀,
    hO, hSub, hu₀3, hv₀3, ha3, hlam₀3, _hjx₀1, _hjy₀1, hY3,
    hu₀_posD, hv₀_posD, hU_eq, hV_eq, hlam_eq, _⟩
  have hS_sub_D : S ⊆ orbitRect 0 Real.pi 0 Real.pi :=
    fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hS_sub_Ω : S ⊆ Ω := fun p hp => hSub (hS_sub_D hp)
  have hU3 : ContDiffOn ℝ 3 U S :=
    ((((Real.contDiff_sin.comp contDiff_fst).contDiffOn).mul hu₀3).congr hU_eq).mono hS_sub_Ω
  have hV3 : ContDiffOn ℝ 3 V S :=
    ((((Real.contDiff_sin.comp contDiff_snd).contDiffOn).mul hv₀3).congr hV_eq).mono hS_sub_Ω
  have hlam3 : ContDiffOn ℝ 3 lam S :=
    (((((Real.contDiff_sin.comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)).contDiffOn).mul hlam₀3).congr hlam_eq).mono hS_sub_Ω
  have hPos : ∀ p ∈ S, 0 < U p ∧ 0 < V p ∧ 0 < U p * V p := by
    intro p hp
    have hpD := hS_sub_D hp
    have hpΩ := hS_sub_Ω hp
    have hUp : 0 < U p := by
      rw [hU_eq p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_posD p hpD)
    have hVp : 0 < V p := by
      rw [hV_eq p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_posD p hpD)
    exact ⟨hUp, hVp, mul_pos hUp hVp⟩
  have hsqrt2 : ContDiffOn ℝ 2 (fun q => Real.sqrt (U q * V q)) S :=
    ((hU3.mul hV3).of_le (by norm_num)).sqrt (fun p hp => (hPos p hp).2.2.ne')
  refine ⟨hU3, hV3, ha3.mono hS_sub_Ω, hY3, hlam3, hPos, hsqrt2, fun p hp => ?_⟩
  have hdU := (hU3.contDiffAt (hO_S.mem_nhds hp)).differentiableAt (by norm_num)
  have hdV := (hV3.contDiffAt (hO_S.mem_nhds hp)).differentiableAt (by norm_num)
  have hUp_ne : (U p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hPos p hp).1.ne'
  have hVp_ne : (V p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hPos p hp).2.1.ne'
  have hdz_ρ : dzConformal μ (fun q => ((U q * V q : ℝ) : ℂ)) p =
      ((U p * V p : ℝ) : ℂ) * wirtingerAreaGrad μ U V p := by
    have hfn : (fun q => ((U q * V q : ℝ) : ℂ)) = fun q => (U q : ℂ) * (V q : ℂ) := by
      funext q; push_cast; rfl
    rw [hfn, dzConformal_mul μ (ComplexDiffAt.ofReal hdU) (ComplexDiffAt.ofReal hdV)]
    unfold wirtingerAreaGrad
    push_cast
    field_simp [hUp_ne, hVp_ne]
  have hdbar_ρ : dbarConformal μ (fun q => ((U q * V q : ℝ) : ℂ)) p =
      ((U p * V p : ℝ) : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) := by
    have hfn : (fun q => ((U q * V q : ℝ) : ℂ)) =
        fun q => starRingEnd ℂ (((U q * V q : ℝ) : ℂ)) :=
      funext fun q => (Complex.conj_ofReal _).symm
    conv_lhs => rw [hfn]
    rw [dbarConformal_conj, hdz_ρ, map_mul, Complex.conj_ofReal]
  exact ⟨hdz_ρ, hdbar_ρ⟩

/-- **Automatic Shrunk-Rectangle Boundary-Flux Vanishing for Both `F_Ω` and Four-Current `(J₁, J₂)`**:
For every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`:
1. For any `C¹` shift `Ω_shift : OrbitPlane → ℂ` on `(0, π)²` with at most simple boundary pole
   `∃ C_Ω ≥ 0, ∀ p ∈ (0, π)², (sin p.1 · sin p.2) · |Ω_shift(p).re/im| ≤ C_Ω` (including `Ω_shift = 0`
   and all bounded `C¹` shifts), `shrunkRectBoundaryFlux` of `frameDefectFluxOmega` tends to `0` as `δ → 0⁺`,
   and its weighted flux components are `C¹` on `(0, π)²`;
2. For all Four-Current parameters `(lam₁, lam₂, μc, νc)`, `shrunkRectBoundaryFlux` of
   `fourCurrentCombinedVec (fourCurrentFluxDbar ...) (fourCurrentFluxDz ...)` tends to `0` as `δ → 0⁺`,
   and its weighted flux components are `C¹` on `(0, π)²`. -/
theorem smoothTwoHorizon_automatic_flux_vanishing
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
    let ρ := fun q => U q * V q
    let T₁ := coulombFrameDefectT1 μ U V a Y lam
    let T₂ := coulombFrameDefectT2 μ U V a Y lam
    let A := coulombShearA μ U V Y lam
    let C := coulombShearC μ U V Y lam
    (∀ (Ω_shift : OrbitPlane → ℂ),
      ComplexContDiffOn 1 Ω_shift S →
      (∃ C_Ω ≥ 0, ∀ p ∈ S,
        (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).re| ≤ C_Ω ∧
        (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).im| ≤ C_Ω) →
      ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 0 p *
          complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) 0 p) S ∧
      ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 1 p *
          complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) 1 p) S ∧
      Tendsto (shrunkRectBoundaryFlux 0 Real.pi 0 Real.pi (dbarRealFluxWeights μ)
        (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift))) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ (lam₁ lam₂ μc νc : ℝ),
      ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 0 p *
          fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
            (fourCurrentFluxDz μ lam₂ ρ T₂) 0 p) S ∧
      ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 1 p *
          fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
            (fourCurrentFluxDz μ lam₂ ρ T₂) 1 p) S ∧
      Tendsto (shrunkRectBoundaryFlux 0 Real.pi 0 Real.pi (dbarRealFluxWeights μ)
        (fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
          (fourCurrentFluxDz μ lam₂ ρ T₂))) (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
  let ρ := fun q => U q * V q
  let T₁ := coulombFrameDefectT1 μ U V a Y lam
  let T₂ := coulombFrameDefectT2 μ U V a Y lam
  let A := coulombShearA μ U V Y lam
  let C := coulombShearC μ U V Y lam
  have hO_S : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  rcases smoothTwoHorizon_interior_regularity_bundle hS with
    ⟨hU3, hV3, ha3, hY3, hlam3, hPos, hsqrt2, _⟩
  rcases coulombFrameDefect_regularity_on_open μ Λ hO_S hU3 hV3 ha3 hY3 hlam3
    (fun p hp => (hPos p hp).1.ne') (fun p hp => (hPos p hp).2.1.ne') with
    ⟨_, _, _, _, _, hA2, hC2, _, hT1_2, hT2_2, _, _, _, _⟩
  rcases smoothTwoHorizon_T1_T2_sin_decay_and_grad_bounds hS with ⟨C_T, hCT_nn, hCT⟩
  rcases smoothTwoHorizon_virasoro_zerothLaw_and_axisRatio hS with
    ⟨Ω_pos, u₀, v₀, lam₀, _, _, _, hO_pos, hSub_pos, hu₀3, hv₀3, _, hlam₀3, _, _, _, hUVW, _⟩
  have hU_cD : ContinuousOn U (orbitRect 0 Real.pi 0 Real.pi) :=
    ((((Real.continuous_sin.comp continuous_fst).continuousOn).mul hu₀3.continuousOn).congr
      (fun q hq => (hUVW q hq).1)).mono hSub_pos
  have hV_cD : ContinuousOn V (orbitRect 0 Real.pi 0 Real.pi) :=
    ((((Real.continuous_sin.comp continuous_snd).continuousOn).mul hv₀3.continuousOn).congr
      (fun q hq => (hUVW q hq).2.1)).mono hSub_pos
  have hlam_cD : ContinuousOn lam (orbitRect 0 Real.pi 0 Real.pi) :=
    (((((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd)).continuousOn).mul hlam₀3.continuousOn).congr
      (fun q hq => (hUVW q hq).2.2)).mono hSub_pos
  rcases exists_nonneg_bound_on_orbitRect (hU_cD.mul hV_cD) with ⟨M_ρ, hMρ_nn, hMρ⟩
  rcases exists_nonneg_bound_on_orbitRect hlam_cD with ⟨M_lam, _, hMlam⟩
  have hexplam_c1 : ComplexContDiffOn 1 (fun q => (Real.exp (lam q) : ℂ)) S :=
    ComplexContDiffOn.ofReal (Real.contDiff_exp.comp_contDiffOn (hlam3.of_le (by norm_num)))
  have hexpnlam_c1 : ComplexContDiffOn 1 (fun q => (Real.exp (-lam q) : ℂ)) S :=
    ComplexContDiffOn.ofReal (Real.contDiff_exp.comp_contDiffOn (hlam3.of_le (by norm_num)).neg)
  have hsqrt_c1 : ComplexContDiffOn 1 (fun q => (Real.sqrt (ρ q) : ℂ)) S :=
    ComplexContDiffOn.ofReal (hsqrt2.of_le (by norm_num))
  have hT1_c1 : ComplexContDiffOn 1 T₁ S := hT1_2.of_le (by decide)
  have hT2_c1 : ComplexContDiffOn 1 T₂ S := hT2_2.of_le (by decide)
  have hdzT1_c1 : ComplexContDiffOn 1 (dzConformal μ T₁) S := hT1_2.dz μ hO_S
  have hdzT2b_c1 : ComplexContDiffOn 1 (dzConformal μ (fun q => starRingEnd ℂ (T₂ q))) S :=
    hT2_2.conj.dz μ hO_S
  have hdbarT2_c1 : ComplexContDiffOn 1 (dbarConformal μ T₂) S := hT2_2.dbar μ hO_S
  obtain ⟨K_d, hKd_def⟩ : ∃ x : ℝ, x = (|μ⁻¹| + 1) * C_T := ⟨_, rfl⟩
  have hKd_nn : 0 ≤ K_d := by rw [hKd_def]; positivity
  -- Helper bounding |(Ω_p * conj(T₁ p) * T₂ p).re/im| ≤ 4 * C_Ω * C_T^2 * (sin p.1 * sin p.2):
  have hΩ_term_bd : ∀ {Ω_v : ℂ} {C_Ω : ℝ} {p : OrbitPlane},
      p ∈ S → 0 ≤ C_Ω →
      (Real.sin p.1 * Real.sin p.2) * |Ω_v.re| ≤ C_Ω →
      (Real.sin p.1 * Real.sin p.2) * |Ω_v.im| ≤ C_Ω →
      |(Ω_v * starRingEnd ℂ (T₁ p) * T₂ p).re| ≤
        4 * C_Ω * C_T ^ 2 * (Real.sin p.1 * Real.sin p.2) ∧
      |(Ω_v * starRingEnd ℂ (T₁ p) * T₂ p).im| ≤
        4 * C_Ω * C_T ^ 2 * (Real.sin p.1 * Real.sin p.2) := by
    intro Ω_v C_Ω p hp hCΩ_nn hΩr hΩi
    let s : ℝ := Real.sin p.1 * Real.sin p.2
    have hs_pos : 0 < s := mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
    have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hfac : Ω_v * starRingEnd ℂ (T₁ p) * T₂ p =
        ((s : ℂ) * Ω_v) * ((starRingEnd ℂ (T₁ p) / (s : ℂ)) * T₂ p) := by
      field_simp [hsC_ne]
    rw [hfac]
    have hsΩ : |((s : ℂ) * Ω_v).re| ≤ C_Ω ∧ |((s : ℂ) * Ω_v).im| ≤ C_Ω := by
      refine ⟨?_, ?_⟩
      · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hs_pos]; exact hΩr
      · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hs_pos]; exact hΩi
    have hT1s : |(starRingEnd ℂ (T₁ p) / (s : ℂ)).re| ≤ C_T ∧
        |(starRingEnd ℂ (T₁ p) / (s : ℂ)).im| ≤ C_T := by
      rw [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.conj_re, Complex.conj_im,
        abs_div, abs_div, abs_neg, abs_of_pos hs_pos,
        div_le_iff₀ hs_pos, div_le_iff₀ hs_pos]
      exact ⟨(hCT p hp).1.1, (hCT p hp).1.2.1⟩
    have hT2s : |(T₂ p).re| ≤ C_T * s ∧ |(T₂ p).im| ≤ C_T * s :=
      ⟨(hCT p hp).1.2.2.1, (hCT p hp).1.2.2.2⟩
    have hm1 := complex_re_im_mul_bound hCT_nn (mul_nonneg hCT_nn hs_pos.le) hT1s hT2s
    have hm2 := complex_re_im_mul_bound hCΩ_nn (by positivity) hsΩ hm1
    exact ⟨hm2.1.trans (by linarith), hm2.2.trans (by linarith)⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: frameDefectFluxOmega for any Ω_shift with simple-pole bound
    intro Ω_shift hΩ_c1 ⟨C_Ω, hCΩ_nn, hCΩ⟩
    have hF_c1 : ComplexContDiffOn 1 (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) S :=
      hsqrt_c1.mul
        ((((hexplam_c1.mul hT1_c1.conj).mul hdzT1_c1).add
          ((hexpnlam_c1.mul hT2_c1).mul hdzT2b_c1)).add
          ((hΩ_c1.mul hT1_c1.conj).mul hT2_c1))
    have hw0_c1 : ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 0 p *
          complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) 0 p) S :=
      contDiffOn_const.mul hF_c1.1
    have hw1_c1 : ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 1 p *
          complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) 1 p) S :=
      contDiffOn_const.mul hF_c1.2
    obtain ⟨M_F, hMF_def⟩ : ∃ x : ℝ,
        x = (|μ⁻¹| + 1) * Real.sqrt M_ρ *
          (4 * Real.exp M_lam * C_T * K_d + 4 * C_Ω * C_T ^ 2) := ⟨_, rfl⟩
    have hMF_nn : 0 ≤ M_F := by rw [hMF_def]; positivity
    have hBoundF : ∀ (i : Fin 2), ∀ p ∈ S,
        |dbarRealFluxWeights μ i p *
          complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift) i p| ≤
          M_F * (Real.sin p.1 * Real.sin p.2) := by
      intro i p hp
      have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi :=
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      let s : ℝ := Real.sin p.1 * Real.sin p.2
      have hs_pos : 0 < s := mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
        (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
      rcases hCT p hp with ⟨⟨hT1r, hT1i, hT2r, hT2i⟩,
        ⟨h1xr, h1yr, h1xi, h1yi, h2xr, h2yr, h2xi, h2yi⟩, _⟩
      have hd1 := (dz_dbar_component_bounds_of_dx_dy (μ := μ) hCT_nn h1xr h1yr h1xi h1yi).1
      have hd2 := (dz_dbar_component_bounds_of_dx_dy (μ := μ) hCT_nn h2xr h2yr h2xi h2yi).2.2
      rw [← hKd_def] at hd1 hd2
      have hexp_p : Real.exp (lam p) ≤ Real.exp M_lam :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hMlam p hpD))
      have hexp_m : Real.exp (-lam p) ≤ Real.exp M_lam :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_neg]; exact hMlam p hpD))
      have hsqrt_le : Real.sqrt (ρ p) ≤ Real.sqrt M_ρ :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hMρ p hpD))
      have hterm1 := complex_re_im_mul_bound (mul_nonneg hCT_nn hs_pos.le) hKd_nn
        ⟨by rw [Complex.conj_re]; exact hT1r, by rw [Complex.conj_im, abs_neg]; exact hT1i⟩ hd1
      have hterm2 := complex_re_im_mul_bound (mul_nonneg hCT_nn hs_pos.le) hKd_nn
        ⟨hT2r, hT2i⟩ hd2
      have hterm3 := hΩ_term_bd hp hCΩ_nn (hCΩ p hp).1 (hCΩ p hp).2
      have hF_re_im :
          |(frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift p).re| ≤
            Real.sqrt M_ρ * (4 * Real.exp M_lam * C_T * K_d + 4 * C_Ω * C_T ^ 2) * s ∧
          |(frameDefectFluxOmega μ ρ lam T₁ T₂ Ω_shift p).im| ≤
            Real.sqrt M_ρ * (4 * Real.exp M_lam * C_T * K_d + 4 * C_Ω * C_T ^ 2) * s := by
        unfold frameDefectFluxOmega
        simp only [mul_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.add_re, Complex.add_im, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have he1r : Real.exp (lam p) * |(starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).re| ≤
            Real.exp M_lam * (2 * (C_T * s) * K_d) :=
          mul_le_mul hexp_p hterm1.1 (abs_nonneg _) (Real.exp_pos _).le
        have he1i : Real.exp (lam p) * |(starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).im| ≤
            Real.exp M_lam * (2 * (C_T * s) * K_d) :=
          mul_le_mul hexp_p hterm1.2 (abs_nonneg _) (Real.exp_pos _).le
        have he2r : Real.exp (-lam p) *
            |(T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).re| ≤
            Real.exp M_lam * (2 * (C_T * s) * K_d) :=
          mul_le_mul hexp_m hterm2.1 (abs_nonneg _) (Real.exp_pos _).le
        have he2i : Real.exp (-lam p) *
            |(T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).im| ≤
            Real.exp M_lam * (2 * (C_T * s) * K_d) :=
          mul_le_mul hexp_m hterm2.2 (abs_nonneg _) (Real.exp_pos _).le
        have hr_sum : |Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).re +
            Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).re +
            (Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).re| ≤
            (4 * Real.exp M_lam * C_T * K_d + 4 * C_Ω * C_T ^ 2) * s := by
          have htA := abs_add_le
            (Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).re +
              Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).re)
            (Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).re
          have htB := abs_add_le
            (Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).re)
            (Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).re)
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htB
          have h3r : |(Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).re| ≤ 4 * C_Ω * C_T ^ 2 * s := by
            rw [← mul_assoc]; exact hterm3.1
          linarith
        have hi_sum : |Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).im +
            Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).im +
            (Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).im| ≤
            (4 * Real.exp M_lam * C_T * K_d + 4 * C_Ω * C_T ^ 2) * s := by
          have htA := abs_add_le
            (Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).im +
              Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).im)
            (Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).im
          have htB := abs_add_le
            (Real.exp (lam p) * (starRingEnd ℂ (T₁ p) * dzConformal μ T₁ p).im)
            (Real.exp (-lam p) * (T₂ p * dzConformal μ (fun q => starRingEnd ℂ (T₂ q)) p).im)
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htB
          have h3i : |(Ω_shift p * (starRingEnd ℂ (T₁ p) * T₂ p)).im| ≤ 4 * C_Ω * C_T ^ 2 * s := by
            rw [← mul_assoc]; exact hterm3.2
          linarith
        exact ⟨(mul_le_mul hsqrt_le hr_sum (abs_nonneg _) (Real.sqrt_nonneg _)).trans (by linarith),
               (mul_le_mul hsqrt_le hi_sum (abs_nonneg _) (Real.sqrt_nonneg _)).trans (by linarith)⟩
      fin_cases i
      · dsimp [dbarRealFluxWeights, complexReImVec]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hMF_def]
        have hw : (1 / 2 : ℝ) * |μ⁻¹| ≤ |μ⁻¹| + 1 := by linarith [abs_nonneg μ⁻¹]
        have hm := mul_le_mul hw hF_re_im.1 (abs_nonneg _) (by positivity)
        linarith
      · dsimp [dbarRealFluxWeights, complexReImVec]
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hMF_def]
        have hw : (1 / 2 : ℝ) ≤ |μ⁻¹| + 1 := by linarith [abs_nonneg μ⁻¹]
        have hm := mul_le_mul hw hF_re_im.2 (abs_nonneg _) (by positivity)
        linarith
    exact ⟨hw0_c1, hw1_c1,
      shrunkRectBoundaryFlux_tendsto_zero_of_sin_mul_sin_bound hMF_nn
        hw0_c1.continuousOn hw1_c1.continuousOn (hBoundF 0) (hBoundF 1)⟩
  · -- Part 2: fourCurrentCombinedVec for any (lam₁, lam₂, μc, νc)
    intro lam₁ lam₂ μc νc
    let J₁ := fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂
    let J₂ := fourCurrentFluxDz μ lam₂ ρ T₂
    have hA_c1 : ComplexContDiffOn 1 A S := hA2.of_le (by decide)
    have hC_c1 : ComplexContDiffOn 1 C S := hC2.of_le (by decide)
    have hJ₁_c1 : ComplexContDiffOn 1 J₁ S :=
      hsqrt_c1.mul
        ((((ComplexContDiffOn.const 1 (lam₁ : ℂ) S).mul hdzT1_c1).mul hT1_c1.conj).sub
          ((hT2_c1.mul hT1_c1.conj).mul
            (((ComplexContDiffOn.const 1 (μc : ℂ) S).mul hA_c1).add
              ((ComplexContDiffOn.const 1 (νc : ℂ) S).mul hC_c1.conj))))
    have hJ₂_c1 : ComplexContDiffOn 1 J₂ S :=
      (((ComplexContDiffOn.const 1 (lam₂ : ℂ) S).mul hsqrt_c1).mul hdbarT2_c1).mul hT2_c1.conj
    have hJ_comb_c1 : ComplexContDiffOn 1 (fun p => J₁ p + starRingEnd ℂ (J₂ p)) S :=
      hJ₁_c1.add hJ₂_c1.conj
    have hw0_c1 : ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 0 p * fourCurrentCombinedVec J₁ J₂ 0 p) S :=
      contDiffOn_const.mul hJ_comb_c1.1
    have hw1_c1 : ContDiffOn ℝ 1
        (fun p => dbarRealFluxWeights μ 1 p * fourCurrentCombinedVec J₁ J₂ 1 p) S :=
      contDiffOn_const.mul hJ_comb_c1.2
    obtain ⟨C_AC, hCAC_def⟩ : ∃ x : ℝ, x = (|μc| + |νc|) * C_T := ⟨_, rfl⟩
    have hCAC_nn : 0 ≤ C_AC := by rw [hCAC_def]; positivity
    obtain ⟨M_J, hMJ_def⟩ : ∃ x : ℝ,
        x = (|μ⁻¹| + 1) * Real.sqrt M_ρ *
          (2 * (|lam₁| + |lam₂|) * K_d * C_T + 4 * C_AC * C_T ^ 2) := ⟨_, rfl⟩
    have hMJ_nn : 0 ≤ M_J := by rw [hMJ_def]; positivity
    have hBoundJ : ∀ (i : Fin 2), ∀ p ∈ S,
        |dbarRealFluxWeights μ i p * fourCurrentCombinedVec J₁ J₂ i p| ≤
          M_J * (Real.sin p.1 * Real.sin p.2) := by
      intro i p hp
      have hpD : p ∈ orbitRect 0 Real.pi 0 Real.pi :=
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      let s : ℝ := Real.sin p.1 * Real.sin p.2
      have hs_pos : 0 < s := mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
        (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
      rcases hCT p hp with ⟨⟨hT1r, hT1i, hT2r, hT2i⟩,
        ⟨h1xr, h1yr, h1xi, h1yi, h2xr, h2yr, h2xi, h2yi⟩,
        ⟨hAr, hAi, hCr, hCi⟩⟩
      have hd1 := (dz_dbar_component_bounds_of_dx_dy (μ := μ) hCT_nn h1xr h1yr h1xi h1yi).1
      have hdb2 := (dz_dbar_component_bounds_of_dx_dy (μ := μ) hCT_nn h2xr h2yr h2xi h2yi).2.1
      rw [← hKd_def] at hd1 hdb2
      have hsqrt_le : Real.sqrt (ρ p) ≤ Real.sqrt M_ρ :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hMρ p hpD))
      have hterm1 := complex_re_im_mul_bound hKd_nn (mul_nonneg hCT_nn hs_pos.le) hd1
        ⟨by rw [Complex.conj_re]; exact hT1r, by rw [Complex.conj_im, abs_neg]; exact hT1i⟩
      have hterm2 := complex_re_im_mul_bound hKd_nn (mul_nonneg hCT_nn hs_pos.le) hdb2
        ⟨by rw [Complex.conj_re]; exact hT2r, by rw [Complex.conj_im, abs_neg]; exact hT2i⟩
      let Ω_ac : ℂ := (μc : ℂ) * A p + (νc : ℂ) * starRingEnd ℂ (C p)
      have hΩac_bd : s * |Ω_ac.re| ≤ C_AC ∧ s * |Ω_ac.im| ≤ C_AC := by
        dsimp only [Ω_ac]
        rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.conj_re, Complex.conj_im]
        have hr := abs_add_le (μc * (A p).re) (νc * (C p).re)
        have hi := abs_add_le (μc * (A p).im) (νc * -(C p).im)
        rw [abs_mul, abs_mul] at hr
        rw [abs_mul, abs_mul, abs_neg] at hi
        have hmr := mul_le_mul_of_nonneg_left hr hs_pos.le
        have hmi := mul_le_mul_of_nonneg_left hi hs_pos.le
        have hr_lin : s * (|μc| * |(A p).re| + |νc| * |(C p).re|) =
            |μc| * (Real.sin p.1 * Real.sin p.2 * |(A p).re|) +
              |νc| * (Real.sin p.1 * Real.sin p.2 * |(C p).re|) := by
          dsimp only [s]; ring
        have hi_lin : s * (|μc| * |(A p).im| + |νc| * |(C p).im|) =
            |μc| * (Real.sin p.1 * Real.sin p.2 * |(A p).im|) +
              |νc| * (Real.sin p.1 * Real.sin p.2 * |(C p).im|) := by
          dsimp only [s]; ring
        have hb1 := mul_le_mul_of_nonneg_left hAr (abs_nonneg μc)
        have hb2 := mul_le_mul_of_nonneg_left hCr (abs_nonneg νc)
        have hb3 := mul_le_mul_of_nonneg_left hAi (abs_nonneg μc)
        have hb4 := mul_le_mul_of_nonneg_left hCi (abs_nonneg νc)
        have hc_exp : C_AC = |μc| * C_T + |νc| * C_T := by rw [hCAC_def]; ring
        exact ⟨by linarith, by linarith⟩
      have hterm_ac := hΩ_term_bd hp hCAC_nn hΩac_bd.1 hΩac_bd.2
      have hprod_eq : T₂ p * starRingEnd ℂ (T₁ p) * Ω_ac =
          Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p := by ring
      have hJ_bd :
          |(J₁ p + starRingEnd ℂ (J₂ p)).re| ≤
            Real.sqrt M_ρ * (2 * (|lam₁| + |lam₂|) * K_d * C_T + 4 * C_AC * C_T ^ 2) * s ∧
          |(J₁ p + starRingEnd ℂ (J₂ p)).im| ≤
            Real.sqrt M_ρ * (2 * (|lam₁| + |lam₂|) * K_d * C_T + 4 * C_AC * C_T ^ 2) * s := by
        dsimp only [J₁, J₂]
        unfold fourCurrentFluxDbar fourCurrentFluxDz
        change |((Real.sqrt (ρ p) : ℂ) *
              ((lam₁ : ℂ) * dzConformal μ T₁ p * starRingEnd ℂ (T₁ p) -
                T₂ p * starRingEnd ℂ (T₁ p) * Ω_ac) +
            starRingEnd ℂ ((lam₂ : ℂ) * (Real.sqrt (ρ p) : ℂ) *
              dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p))).re| ≤ _ ∧
          |((Real.sqrt (ρ p) : ℂ) *
              ((lam₁ : ℂ) * dzConformal μ T₁ p * starRingEnd ℂ (T₁ p) -
                T₂ p * starRingEnd ℂ (T₁ p) * Ω_ac) +
            starRingEnd ℂ ((lam₂ : ℂ) * (Real.sqrt (ρ p) : ℂ) *
              dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p))).im| ≤ _
        have hfactor' :
            (Real.sqrt (ρ p) : ℂ) *
                ((lam₁ : ℂ) * dzConformal μ T₁ p * starRingEnd ℂ (T₁ p) -
                  T₂ p * starRingEnd ℂ (T₁ p) * Ω_ac) +
              starRingEnd ℂ ((lam₂ : ℂ) * (Real.sqrt (ρ p) : ℂ) *
                dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)) =
            (Real.sqrt (ρ p) : ℂ) *
              ((lam₁ : ℂ) * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)) -
                (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p) +
                (lam₂ : ℂ) * starRingEnd ℂ (dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p))) := by
          rw [hprod_eq]
          simp only [map_mul, Complex.conj_ofReal]
          ring
        rw [hfactor', Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.conj_re, Complex.conj_im]
        have hl1r : |lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).re| ≤
            |lam₁| * (2 * K_d * (C_T * s)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hterm1.1 (abs_nonneg _)
        have hl1i : |lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).im| ≤
            |lam₁| * (2 * K_d * (C_T * s)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hterm1.2 (abs_nonneg _)
        have hl2r : |lam₂ * (dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).re| ≤
            |lam₂| * (2 * K_d * (C_T * s)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hterm2.1 (abs_nonneg _)
        have hl2i : |lam₂ * -(dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).im| ≤
            |lam₂| * (2 * K_d * (C_T * s)) := by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hterm2.2 (abs_nonneg _)
        have hr_sum : |lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).re -
            (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).re +
            lam₂ * (dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).re| ≤
            (2 * (|lam₁| + |lam₂|) * K_d * C_T + 4 * C_AC * C_T ^ 2) * s := by
          have htA := abs_add_le
            (lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).re -
              (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).re)
            (lam₂ * (dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).re)
          have htB := abs_sub
            (lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).re)
            (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).re
          linarith [hterm_ac.1]
        have hi_sum : |lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).im -
            (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).im +
            lam₂ * -(dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).im| ≤
            (2 * (|lam₁| + |lam₂|) * K_d * C_T + 4 * C_AC * C_T ^ 2) * s := by
          have htA := abs_add_le
            (lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).im -
              (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).im)
            (lam₂ * -(dbarConformal μ T₂ p * starRingEnd ℂ (T₂ p)).im)
          have htB := abs_sub
            (lam₁ * (dzConformal μ T₁ p * starRingEnd ℂ (T₁ p)).im)
            (Ω_ac * starRingEnd ℂ (T₁ p) * T₂ p).im
          linarith [hterm_ac.2]
        exact ⟨(mul_le_mul hsqrt_le hr_sum (abs_nonneg _) (Real.sqrt_nonneg _)).trans (by linarith),
               (mul_le_mul hsqrt_le hi_sum (abs_nonneg _) (Real.sqrt_nonneg _)).trans (by linarith)⟩
      fin_cases i
      · dsimp only [dbarRealFluxWeights, fourCurrentCombinedVec, complexReImVec]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hMJ_def]
        have hw : (1 / 2 : ℝ) * |μ⁻¹| ≤ |μ⁻¹| + 1 := by linarith [abs_nonneg μ⁻¹]
        have hm := mul_le_mul hw hJ_bd.1 (abs_nonneg _) (by positivity)
        dsimp only [s] at hm
        linarith
      · dsimp only [dbarRealFluxWeights, fourCurrentCombinedVec, complexReImVec]
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hMJ_def]
        have hw : (1 / 2 : ℝ) ≤ |μ⁻¹| + 1 := by linarith [abs_nonneg μ⁻¹]
        have hm := mul_le_mul hw hJ_bd.2 (abs_nonneg _) (by positivity)
        dsimp only [s] at hm
        linarith
    exact ⟨hw0_c1, hw1_c1,
      shrunkRectBoundaryFlux_tendsto_zero_of_sin_mul_sin_bound hMJ_nn
        hw0_c1.continuousOn hw1_c1.continuousOn (hBoundJ 0) (hBoundJ 1)⟩

/-- **End-to-End Two-Horizon `Ω`-Shifted Frame-Defect Petrov Type-D Uniqueness**:
For any smooth two-horizon conformal Einstein exterior (`SmoothTwoHorizonConformalEinstein`) —
with **zero** abstract `(T₁, T₂)` or `(I)–(II)` hypotheses, **zero** boundary-flux vanishing
hypothesis, and **zero** `E p₀ ≠ 0` hypothesis — if `Ω_shift` is `C¹` on `(0, π)²` with at most
simple boundary pole `(sin x · sin y) |Ω_shift| ≤ C_Ω` and `K(Ω_shift)` is strictly positive
definite on `(0, π)²`, then `T₁ ≡ 0`, `T₂ ≡ 0`, `M₊ ≡ 0`, `M₋ ≡ 0`, `E ≠ 0` everywhere on `(0, π)²`,
and the spacetime is globally Petrov Type D (`N₊ / E = -1`, `N₋ / E = -1`, `Q_ℂ = 1`). -/
theorem smoothTwoHorizon_omega_coercive_petrovTypeD
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam)
    (Ω_shift : OrbitPlane → ℂ)
    (hΩ_c1 : ComplexContDiffOn 1 Ω_shift (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi))
    (hΩ_pole : ∃ C_Ω ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).re| ≤ C_Ω ∧
      (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).im| ≤ C_Ω)
    (hCoerc : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let n2 := wirtingerCosmoWeightSq μ Λ U V a p;
      let L := wirtingerAreaGrad μ U V p;
      let Sz := wirtingerRatioGrad μ U V p;
      let jz := wirtingerTwist μ V Y p;
      0 < frameDefectHermitianK11 n2 Sz jz (Ω_shift p) ∧
      0 < frameDefectHermitianK22 n2 Sz jz (Ω_shift p) ∧
      Complex.normSq (frameDefectHermitianK12 L Sz jz (Ω_shift p) (dbarConformal μ Ω_shift p)) <
        frameDefectHermitianK11 n2 Sz jz (Ω_shift p) *
          frameDefectHermitianK22 n2 Sz jz (Ω_shift p)) :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
  have hO_S : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hμ : μ ≠ 0 := hS.1
  rcases smoothTwoHorizon_interior_regularity_bundle hS with
    ⟨hU3, hV3, ha3, hY3, hlam3, hPos, _, hρ_deriv⟩
  rcases coulombFrameDefect_regularity_on_open μ Λ hO_S hU3 hV3 ha3 hY3 hlam3
    (fun p hp => (hPos p hp).1.ne') (fun p hp => (hPos p hp).2.1.ne') with
    ⟨hL2, _, _, _, _, hA2, hC2, hE2, hT1_2, hT2_2, _, _, _, _⟩
  rcases (smoothTwoHorizon_automatic_flux_vanishing hS).1 Ω_shift hΩ_c1 hΩ_pole with
    ⟨hF0_c1, hF1_c1, hFlux⟩
  rcases (smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing hS).2.2 with
    ⟨p₀, hp₀, _, hEp₀_ne⟩
  rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    heqV, heqU, heqY, heqA, hvirS, hvirI, hCoul, _⟩
  have hSys := einstein_implies_full_frame_defect_and_bochner_system hμ hO_S
    hU3 hV3 ha3 hY3 hlam3
    (fun p hp => (hPos p hp).1.ne') (fun p hp => (hPos p hp).2.1.ne')
    heqV heqU heqY heqA hvirS hvirI hCoul
  exact frame_defect_vanishing_and_typeD_of_omega_coercive
    (ρ := fun q => U q * V q) (lam := lam) (a := a)
    (n2 := wirtingerCosmoWeightSq μ Λ U V a)
    (E := wirtingerSelfDualWeyl μ Λ U V a Y)
    (Np := coulombWeylNp μ U V a Y lam)
    (Nm := coulombWeylNm μ U V a Y lam)
    (L := wirtingerAreaGrad μ U V)
    (Sz := wirtingerRatioGrad μ U V)
    (jz := wirtingerTwist μ V Y)
    (beta := coulombBoostDrift μ V Y lam)
    (A := coulombShearA μ U V Y lam)
    (C := coulombShearC μ U V Y lam)
    (T₁ := coulombFrameDefectT1 μ U V a Y lam)
    (T₂ := coulombFrameDefectT2 μ U V a Y lam)
    (Mp := coulombTypeDDefectMp μ Λ U V a Y lam)
    (Mm := coulombTypeDDefectMm μ Λ U V a Y lam)
    (Ω := Ω_shift)
    hμ hF0_c1 hF1_c1
    ((hU3.mul hV3).of_le (by norm_num))
    (hlam3.of_le (by norm_num))
    hT1_2 hT2_2 hΩ_c1
    (fun p hp => (hPos p hp).2.2)
    (fun p hp => (hρ_deriv p hp).2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p hp => (hSys p hp).2.2.2.1.1)
    (fun p hp => (hSys p hp).2.2.2.1.2)
    hCoerc hFlux
    (hE2.1.of_le (by norm_num)) (hE2.2.of_le (by norm_num))
    hA2.continuousOn hC2.continuousOn hL2.continuousOn
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p hp => (hSys p hp).2.2.1.1)
    (fun p hp => (hSys p hp).2.2.1.2)
    (fun p hp => (hSys p hp).1.1)
    (fun p hp => (hSys p hp).1.2)
    ⟨p₀, hp₀, hEp₀_ne⟩

/-- **End-to-End Two-Horizon Petrov Type-D Uniqueness under Theorem 8 (`Re E ≥ 0`) or
Theorem 11 Negative-`Re E` Barrier (`e^{2a} Re E ≥ -(127/100) n²`)**:
Every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam` satisfying either
`(a)` `(E p).re ≥ 0 ∧ ‖j_z(p)‖² ≤ n²(p)` on `(0, π)²` (Theorem 8, including all static exteriors), or
`(b)` `e^{2a(p)} (E p).re ≥ -(127 / 100) n²(p) ∧ ‖j_z(p)‖² ≤ (121 / 400) n²(p)` on `(0, π)²` (Theorem 11)
has `T₁ ≡ 0`, `T₂ ≡ 0`, `E ≠ 0` everywhere on `(0, π)²`, and is globally Petrov Type D (`N_± / E = -1`). -/
theorem smoothTwoHorizon_reE_or_negativeBarrier_petrovTypeD
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam)
    (hCone :
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        0 ≤ (wirtingerSelfDualWeyl μ Λ U V a Y p).re ∧
        Complex.normSq (wirtingerTwist μ V Y p) ≤ wirtingerCosmoWeightSq μ Λ U V a p) ∨
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        -(127 / 100) * wirtingerCosmoWeightSq μ Λ U V a p ≤
          Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re ∧
        Complex.normSq (wirtingerTwist μ V Y p) ≤
          (121 / 400) * wirtingerCosmoWeightSq μ Λ U V a p)) :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  have hΛ : 0 < Λ := hS.2.1
  refine smoothTwoHorizon_omega_coercive_petrovTypeD hS (fun _ => 0)
    (ComplexContDiffOn.const 1 0 _)
    ⟨0, le_rfl, fun p _ => by simp⟩ ?_
  intro p hp
  dsimp only
  have hdbar0 : dbarConformal μ (fun _ : OrbitPlane => (0 : ℂ)) p = 0 := dbarConformal_const μ 0 p
  rw [hdbar0]
  set n2 := wirtingerCosmoWeightSq μ Λ U V a p
  set L := wirtingerAreaGrad μ U V p
  set Sz := wirtingerRatioGrad μ U V p
  set jz := wirtingerTwist μ V Y p
  have hn2_pos : 0 < n2 := by
    dsimp only [n2]; unfold wirtingerCosmoWeightSq
    have h1 := Complex.normSq_nonneg (wirtingerAreaGrad μ U V p)
    have h2 : 0 < (Λ / 3) * Real.exp (2 * a p) := by positivity
    linarith
  have hL_le : Complex.normSq L ≤ n2 := by
    dsimp only [n2, L]; unfold wirtingerCosmoWeightSq
    have h2 : 0 < (Λ / 3) * Real.exp (2 * a p) := by positivity
    linarith
  have hE_re_id : Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re =
      n2 - Complex.normSq Sz + Complex.normSq jz := by
    unfold wirtingerSelfDualWeyl
    rw [Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    dsimp only [n2, Sz, jz]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.normSq_apply]
    ring
  rcases hCone with hThm8 | hThm11
  · rcases hThm8 p hp with ⟨hReE_nn, hjz_le⟩
    have he2a_ReE : 0 ≤ Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re :=
      mul_nonneg (Real.exp_pos _).le hReE_nn
    have hSz_le : Complex.normSq Sz ≤ n2 + Complex.normSq jz := by linarith
    rcases theorem8_reE_nonneg_low_twist_coercive hn2_pos hL_le hSz_le hjz_le with
      ⟨h11, h22, hdet, _⟩
    exact ⟨h11, h22, hdet⟩
  · rcases hThm11 p hp with ⟨hReE_lb, hjz_le⟩
    have hSz_le : Complex.normSq Sz ≤ (227 / 100) * n2 + Complex.normSq jz := by linarith
    rcases theorem11_negative_reE_barrier_coercive hn2_pos hL_le hSz_le hjz_le with
      ⟨h11, h22, hdet, _⟩
    exact ⟨h11, h22, hdet⟩

/-- **End-to-End Two-Horizon Unconditional Non-Perturbative Slow-Rotation Petrov Type-D Uniqueness**:
For every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam` (`0 < Ab`, `0 < Ac`,
`|J| ≤ slowRotationThresholdJ0 Λ Ab Ac = 10⁻²³ Λ³ min(Ab, Ac)⁴`) satisfying the Theorem 15/16
area-metric twist bound `‖j_z(p)‖² ≤ (1 / 4) (K |J| / (Λ² √Λ min(Ab, Ac)⁴))² e^{2a(p)}`
(`|j|_{h₂}² = 4 e^{-2a} ‖j_z‖²`) and Theorem 16(a) Duhamel negative-`Re E` floor
`-(u + 2 θ + (41 / 10) θ N_*) Λ ≤ (E p).re` (`θ = 1 / 100`, `0 ≤ u ≤ 21 / 1000`),
`T₁ ≡ 0`, `T₂ ≡ 0`, `E ≠ 0` everywhere on `(0, π)²`, and the exterior is globally Petrov Type D. -/
theorem smoothTwoHorizon_slowRotation_petrovTypeD
    {μ Λ Ab Ac J u : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam)
    (hAb : 0 < Ab) (hAc : 0 < Ac)
    (hJ : |J| ≤ slowRotationThresholdJ0 Λ Ab Ac)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 21 / 1000)
    (hjz_bound : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let K : ℝ := (13 / 10) * (10 : ℝ) ^ 22;
      let j_sup := K * |J| / (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4);
      Complex.normSq (wirtingerTwist μ V Y p) ≤ (1 / 4) * j_sup ^ 2 * Real.exp (2 * a p))
    (hReE_floor : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let θ : ℝ := 1 / 100;
      let x₀ := (123 / 20) * Real.pi ^ 2 * θ / (1 - 2 * θ);
      let Nstar := Real.pi / ((1 - x₀) * Real.sqrt (1 - 2 * θ));
      -(u + 2 * θ + (41 / 10) * θ * Nstar) * Λ ≤
        (wirtingerSelfDualWeyl μ Λ U V a Y p).re) :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  have hΛ : 0 < Λ := hS.2.1
  rcases theorem16b_slow_rotation_threshold_scaling hΛ hAb hAc hJ with ⟨_, hjsup_sq⟩
  rcases theorem16a_gap_closure_and_coercivity (θ := 1 / 100) hΛ
    (by norm_num) le_rfl hu_nn hu_le with ⟨_, _, _, _, _, _, _, hCoerc16⟩
  refine smoothTwoHorizon_omega_coercive_petrovTypeD hS (fun _ => 0)
    (ComplexContDiffOn.const 1 0 _)
    ⟨0, le_rfl, fun p _ => by simp⟩ ?_
  intro p hp
  dsimp only
  rw [dbarConformal_const μ 0 p]
  have he2a_pos : 0 < Real.exp (2 * a p) := Real.exp_pos _
  have hjz_θ : Complex.normSq (wirtingerTwist μ V Y p) ≤ (1 / 100) * Λ * Real.exp (2 * a p) := by
    have h1 := hjz_bound p hp
    dsimp only at h1
    have h2 : (1 / 4) * ((13 / 10 : ℝ) * 10 ^ 22 * |J| / (Λ ^ 2 * Real.sqrt Λ * min Ab Ac ^ 4)) ^ 2 *
        Real.exp (2 * a p) ≤ (1 / 4) * (4 * (1 / 100) * Λ) * Real.exp (2 * a p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjsup_sq (by norm_num)) he2a_pos.le
    linarith
  have hE_re_id : Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re =
      wirtingerCosmoWeightSq μ Λ U V a p -
        Complex.normSq (wirtingerRatioGrad μ U V p) +
        Complex.normSq (wirtingerTwist μ V Y p) := by
    unfold wirtingerSelfDualWeyl
    rw [Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.normSq_apply]
    ring
  have hfl := mul_le_mul_of_nonneg_right (hReE_floor p hp) he2a_pos.le
  have hSz_bd : Complex.normSq (wirtingerRatioGrad μ U V p) ≤
      wirtingerCosmoWeightSq μ Λ U V a p + Complex.normSq (wirtingerTwist μ V Y p) +
        (u + 2 * (1 / 100) + (41 / 10) * (1 / 100) *
          (Real.pi / ((1 - (123 / 20) * Real.pi ^ 2 * (1 / 100) / (1 - 2 * (1 / 100))) *
            Real.sqrt (1 - 2 * (1 / 100))))) * Λ * Real.exp (2 * a p) := by
    linarith
  exact hCoerc16 (Real.exp (2 * a p)) (wirtingerAreaGrad μ U V p)
    (wirtingerRatioGrad μ U V p) (wirtingerTwist μ V Y p) he2a_pos hjz_θ hSz_bd

/-- **End-to-End Two-Horizon All-Spin Four-Current `(J₁, J₂)` Petrov Type-D Uniqueness**:
For any `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam` and Four-Current parameters
`0 < lam₁`, `0 < lam₂`, `μc, νc ∈ ℝ` satisfying `0 < K₁₁` and `‖κ‖² < 4 K₁₁ K₂₂` on `(0, π)²`
— with **zero** boundary-flux vanishing hypothesis and **zero** `E p₀ ≠ 0` hypothesis —
`T₁ ≡ 0`, `T₂ ≡ 0`, `M₊ ≡ 0`, `M₋ ≡ 0`, `E ≠ 0` everywhere on `(0, π)²`, and the exterior is
globally Petrov Type D (`N₊ / E = -1`, `N₋ / E = -1`, `Q_ℂ = 1`). -/
theorem smoothTwoHorizon_fourCurrent_petrovTypeD
    {μ Λ lam₁ lam₂ μc νc : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam)
    (hCoerc : ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let n2 := wirtingerCosmoWeightSq μ Λ U V a p;
      let L := wirtingerAreaGrad μ U V p;
      let A := coulombShearA μ U V Y lam p;
      let C := coulombShearC μ U V Y lam p;
      let beta := coulombBoostDrift μ V Y lam p;
      0 < fourCurrentK11 lam₁ lam₂ μc νc n2 A C beta ∧
      Complex.normSq (fourCurrentKappa lam₁ lam₂ μc νc L A C beta) <
        4 * fourCurrentK11 lam₁ lam₂ μc νc n2 A C beta *
          fourCurrentK22 lam₁ lam₂ μc νc n2 A C beta) :
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  let S := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
  have hO_S : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hμ : μ ≠ 0 := hS.1
  rcases smoothTwoHorizon_interior_regularity_bundle hS with
    ⟨hU3, hV3, ha3, hY3, hlam3, hPos, _, hρ_deriv⟩
  rcases coulombFrameDefect_regularity_on_open μ Λ hO_S hU3 hV3 ha3 hY3 hlam3
    (fun p hp => (hPos p hp).1.ne') (fun p hp => (hPos p hp).2.1.ne') with
    ⟨hL2, _, _, _, _, hA2, hC2, hE2, hT1_2, hT2_2, _, _, _, _⟩
  rcases (smoothTwoHorizon_automatic_flux_vanishing hS).2 lam₁ lam₂ μc νc with
    ⟨hF0_c1, hF1_c1, hFlux⟩
  rcases (smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing hS).2.2 with
    ⟨p₀, hp₀, _, hEp₀_ne⟩
  rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    heqV, heqU, heqY, heqA, hvirS, hvirI, hCoul, _⟩
  have hSys := einstein_implies_full_frame_defect_and_bochner_system hμ hO_S
    hU3 hV3 ha3 hY3 hlam3
    (fun p hp => (hPos p hp).1.ne') (fun p hp => (hPos p hp).2.1.ne')
    heqV heqU heqY heqA hvirS hvirI hCoul
  have hB3 : ∀ p ∈ S,
      dbarConformal μ (coulombShearA μ U V Y lam) p =
        -starRingEnd ℂ (coulombBoostDrift μ V Y lam p) * coulombShearA μ U V Y lam p -
          (1 / 2 : ℂ) * (starRingEnd ℂ (wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p +
            wirtingerAreaGrad μ U V p * starRingEnd ℂ (coulombShearA μ U V Y lam p)) ∧
      dzConformal μ (coulombShearC μ U V Y lam) p =
        coulombBoostDrift μ V Y lam p * coulombShearC μ U V Y lam p -
          (1 / 2 : ℂ) * (wirtingerAreaGrad μ U V p * coulombShearC μ U V Y lam p +
            starRingEnd ℂ (wirtingerAreaGrad μ U V p) *
              starRingEnd ℂ (coulombShearC μ U V Y lam p)) := by
    intro p hp
    have hnh := hO_S.mem_nhds hp
    exact (conformal_wirtinger_b3_b4_of_einstein hμ
      ((hU3.contDiffAt hnh).of_le (by norm_num))
      ((hV3.contDiffAt hnh).of_le (by norm_num))
      ((ha3.contDiffAt hnh).of_le (by norm_num))
      ((hY3.contDiffAt hnh).of_le (by norm_num))
      ((hlam3.contDiffAt hnh).of_le (by norm_num))
      (hPos p hp).1.ne' (hPos p hp).2.1.ne'
      (heqV p hp) (heqU p hp) (heqY p hp) (heqA p hp)
      (sub_eq_zero.mp (hCoul p hp))).2.2.2.2
  exact theorem10_four_current_vanishing_and_typeD
    (ρ := fun q => U q * V q) (a := a)
    (n2 := wirtingerCosmoWeightSq μ Λ U V a)
    (E := wirtingerSelfDualWeyl μ Λ U V a Y)
    (Np := coulombWeylNp μ U V a Y lam)
    (Nm := coulombWeylNm μ U V a Y lam)
    (L := wirtingerAreaGrad μ U V)
    (beta := coulombBoostDrift μ V Y lam)
    (A := coulombShearA μ U V Y lam)
    (C := coulombShearC μ U V Y lam)
    (T₁ := coulombFrameDefectT1 μ U V a Y lam)
    (T₂ := coulombFrameDefectT2 μ U V a Y lam)
    (Mp := coulombTypeDDefectMp μ Λ U V a Y lam)
    (Mm := coulombTypeDDefectMm μ Λ U V a Y lam)
    hμ hlam₁ hlam₂ hF0_c1 hF1_c1
    ((hU3.mul hV3).of_le (by norm_num))
    (hA2.of_le (by decide)) (hC2.of_le (by decide))
    hT1_2 hT2_2
    (fun p hp => (hPos p hp).2.2)
    (fun p hp => (hρ_deriv p hp).2)
    (fun p hp => (hρ_deriv p hp).1)
    (fun p hp => (hB3 p hp).1)
    (fun p hp => (hB3 p hp).2)
    (fun p hp => (hSys p hp).2.2.2.1.1)
    (fun p hp => (hSys p hp).2.2.2.1.2)
    hCoerc hFlux
    (hE2.1.of_le (by norm_num)) (hE2.2.of_le (by norm_num))
    hL2.continuousOn
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p hp => (hSys p hp).2.2.1.1)
    (fun p hp => (hSys p hp).2.2.1.2)
    (fun p hp => (hSys p hp).1.1)
    (fun p hp => (hSys p hp).1.2)
    ⟨p₀, hp₀, hEp₀_ne⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
