import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieveKernels
import TruthMines.UnconditionalPrimeGaps.Probe12BandTubes

/-!
# Real-Valued Truncated 2-Probe Kernel and Zero-Calculus `$L^1$` Perturbation Bounds

1. Defines the real-valued `cMax`-truncated 2-probe kernel `probe2KernelR_trunc` (matching
   `probe2KernelC` with `Ioc 0 cMax` in place of `Ioi 0`) and proves `probe2Density_eq_trunc`
   for any `P1 P2 : SmoothTruncProbe` with `cMax = min P1.cutoff P2.cutoff`.
2. Proves the exact `conv1Dx + conv1Dy` cancellation in `probe2H2dR` for symmetric `(P, P)` and
   symmetrized `(P1, P2) + (P2, P1)` pairs.
3. Proves zero-calculus `$L^1$`/`sup` perturbation bounds `abs_probe1Density_sub_le` and
   `abs_probe2KernelR_trunc_sub_le` on `[0, α]^2` using only `InChebTube` sup-errors and
   `$L^1$` norms on `[0, L]` (`2 * α + cMax ≤ L`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Section 1: Real-Valued 1D/2D Convolutions and Truncated 2-Probe Kernel -/

def shift1DR (u : ℝ → ℝ) (r : ℝ) : ℝ → ℝ := fun l => u (r + l)
def sumArg2DR (u : ℝ → ℝ) (x y : ℝ) : ℝ := u (x + y)

def conv1DR (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a : ℝ, (if 0 ≤ a then u a else 0) * (if 0 ≤ x - a then v (x - a) else 0)

def conv1DxR (u : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ a : ℝ, (if 0 ≤ a then u a else 0) * (if 0 ≤ x - a ∧ 0 ≤ y then F (x - a) y else 0)

def conv1DyR (v : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ b : ℝ, (if 0 ≤ b then v b else 0) * (if 0 ≤ x ∧ 0 ≤ y - b then F x (y - b) else 0)

def conv2DR (F G : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ a : ℝ, ∫ b : ℝ,
    (if 0 ≤ a ∧ 0 ≤ b then F a b else 0) *
      (if 0 ≤ x - a ∧ 0 ≤ y - b then G (x - a) (y - b) else 0)

def probe1KernelR (b : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * b |ξ - η| + (1 / 2 : ℝ) * b (ξ + η)

def probe2Line1R (b e ep : ℝ → ℝ) (x y : ℝ) : ℝ :=
  conv1DxR e (probe1KernelR b) x y +
    conv1DyR e (probe1KernelR b) x y +
    conv2DR (sumArg2DR ep) (probe1KernelR b) x y

def corrMinConv1DR (cMax : ℝ) (bp ep : ℝ → ℝ) (z q : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc (0 : ℝ) cMax,
    min r z * conv1DR (shift1DR bp r) (shift1DR ep r) q

def corrMinSymTensorR (cMax : ℝ) (bp ep : ℝ → ℝ) (z q1 q2 : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc (0 : ℝ) cMax,
    min r z * (bp (r + q1) * ep (r + q2) + ep (r + q1) * bp (r + q2))

def probe2Line2R_trunc (cMax : ℝ) (bp ep : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / 4 : ℝ) *
    ((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp ep y (x - y) else 0) +
      (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp ep x (y - x) else 0) -
      ∫ z : ℝ,
        if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensorR cMax bp ep z (x - z) (y - z)
        else 0)

def probe2H2dR (b bp e ep : ℝ → ℝ) (q1 q2 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (e q1 * bp q2 + ep q1 * b q2) +
    (1 / 4 : ℝ) * (conv1DxR bp (sumArg2DR ep) q1 q2 - conv1DxR ep (sumArg2DR bp) q1 q2) +
    (1 / 4 : ℝ) * (conv1DyR ep (sumArg2DR bp) q1 q2 - conv1DyR bp (sumArg2DR ep) q1 q2)

def corrTailConv1DR (cMax : ℝ) (u v : ℝ → ℝ) (z q : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc (0 : ℝ) cMax,
    if z < r then conv1DR (shift1DR u r) (shift1DR v r) q else 0

def corrTailH2dR (cMax : ℝ) (b bp e ep : ℝ → ℝ) (z q1 q2 : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc (0 : ℝ) cMax,
    if z < r then
      probe2H2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) q1 q2
    else 0

def probe2Line3R_trunc (cMax : ℝ) (b bp e ep : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp e y (x - y) else 0) +
    (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b ep x (y - x) else 0) +
    ∫ z : ℝ,
      if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2dR cMax b bp e ep z (x - z) (y - z)
      else 0

def probe2G2dR (b bp e ep : ℝ → ℝ) (q1 q2 : ℝ) : ℝ :=
  e q1 * b q2 +
    (1 / 2 : ℝ) * conv1DxR e (sumArg2DR bp) q1 q2 +
    (1 / 2 : ℝ) * conv1DyR b (sumArg2DR ep) q1 q2 +
    (1 / 4 : ℝ) * conv2DR (sumArg2DR bp) (sumArg2DR ep) q1 q2

def probe2Line4R_trunc (cMax : ℝ) (b bp e ep : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∫ r : ℝ in Ioc (0 : ℝ) cMax,
    probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) x y) -
  (∫ r : ℝ in Ioc (0 : ℝ) cMax,
    if 0 ≤ x - r ∧ 0 ≤ y - r then
      probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r)
    else 0)

def probe2KernelR_trunc (cMax : ℝ) (b bp e ep : ℝ → ℝ) (x y : ℝ) : ℝ :=
  probe2Line1R b e ep x y +
    probe2Line2R_trunc cMax bp ep x y +
    probe2Line3R_trunc cMax b bp e ep x y +
    probe2Line4R_trunc cMax b bp e ep x y

/-! ## Section 2: Exact `ℂ`-to-`ℝ` and `Ioi 0`-to-`Ioc 0 cMax` Bridge (`probe2Density_eq_trunc`) -/

private lemma ofReal_integral {g : ℝ → ℝ} :
    ((∫ r : ℝ, g r : ℝ) : ℂ) = ∫ r : ℝ, (g r : ℂ) :=
  integral_ofReal.symm

private lemma ofReal_setIntegral_Ioc {cMax : ℝ} {g : ℝ → ℝ} :
    ((∫ r in Ioc (0 : ℝ) cMax, g r : ℝ) : ℂ) = ∫ r in Ioc (0 : ℝ) cMax, (g r : ℂ) :=
  integral_ofReal.symm

private lemma ofReal_ite_zero (P : Prop) [Decidable P] (r : ℝ) :
    ((if P then r else 0 : ℝ) : ℂ) = if P then (r : ℂ) else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma conv1D_ofReal (u v : ℝ → ℝ) (x : ℝ) :
    conv1D (fun l => (u l : ℂ)) (fun l => (v l : ℂ)) x = (conv1DR u v x : ℂ) := by
  unfold conv1D conv1DR
  rw [ofReal_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp [ofReal_ite_zero]

private lemma conv1Dx_ofReal (u : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    conv1Dx (fun l => (u l : ℂ)) (fun a b => (F a b : ℂ)) x y = (conv1DxR u F x y : ℂ) := by
  unfold conv1Dx conv1DxR
  rw [ofReal_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp [ofReal_ite_zero]

private lemma conv1Dy_ofReal (v : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    conv1Dy (fun l => (v l : ℂ)) (fun a b => (F a b : ℂ)) x y = (conv1DyR v F x y : ℂ) := by
  unfold conv1Dy conv1DyR
  rw [ofReal_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp [ofReal_ite_zero]

private lemma conv2D_ofReal (F G : ℝ → ℝ → ℝ) (x y : ℝ) :
    conv2D (fun a b => (F a b : ℂ)) (fun a b => (G a b : ℂ)) x y = (conv2DR F G x y : ℂ) := by
  unfold conv2D conv2DR
  rw [ofReal_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [ofReal_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp [ofReal_ite_zero]

private lemma probe1KernelC_ofReal (b : ℝ → ℝ) (x y : ℝ) :
    probe1KernelC (fun l => (b l : ℂ)) x y = (probe1KernelR b x y : ℂ) := by
  unfold probe1KernelC probe1KernelR; push_cast; ring

private lemma probe2H2dC_ofReal (b bp e ep : ℝ → ℝ) (q1 q2 : ℝ) :
    probe2H2dC (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
      (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) q1 q2 = (probe2H2dR b bp e ep q1 q2 : ℂ) := by
  unfold probe2H2dC probe2H2dR tensor2D
  change -((1 / 2 : ℝ) : ℂ) * ((e q1 : ℂ) * (bp q2 : ℂ) + (ep q1 : ℂ) * (b q2 : ℂ)) +
      ((1 / 4 : ℝ) : ℂ) * (conv1Dx (fun l => (bp l : ℂ)) (fun a b => (sumArg2DR ep a b : ℂ)) q1 q2 -
        conv1Dx (fun l => (ep l : ℂ)) (fun a b => (sumArg2DR bp a b : ℂ)) q1 q2) +
      ((1 / 4 : ℝ) : ℂ) * (conv1Dy (fun l => (ep l : ℂ)) (fun a b => (sumArg2DR bp a b : ℂ)) q1 q2 -
        conv1Dy (fun l => (bp l : ℂ)) (fun a b => (sumArg2DR ep a b : ℂ)) q1 q2) = _
  rw [conv1Dx_ofReal, conv1Dx_ofReal, conv1Dy_ofReal, conv1Dy_ofReal]
  push_cast; ring

private lemma probe2G2dC_ofReal (b bp e ep : ℝ → ℝ) (q1 q2 : ℝ) :
    probe2G2dC (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
      (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) q1 q2 = (probe2G2dR b bp e ep q1 q2 : ℂ) := by
  unfold probe2G2dC probe2G2dR tensor2D
  change (e q1 : ℂ) * (b q2 : ℂ) +
      ((1 / 2 : ℝ) : ℂ) * conv1Dx (fun l => (e l : ℂ)) (fun a b => (sumArg2DR bp a b : ℂ)) q1 q2 +
      ((1 / 2 : ℝ) : ℂ) * conv1Dy (fun l => (b l : ℂ)) (fun a b => (sumArg2DR ep a b : ℂ)) q1 q2 +
      ((1 / 4 : ℝ) : ℂ) * conv2D (fun a b => (sumArg2DR bp a b : ℂ)) (fun a b => (sumArg2DR ep a b : ℂ)) q1 q2 = _
  rw [conv1Dx_ofReal, conv1Dy_ofReal, conv2D_ofReal]
  push_cast; ring

private lemma setIntegral_Ioi_eq_Ioc_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {cMax : ℝ} (_hc : 0 ≤ cMax) {f : ℝ → E} (hzero : ∀ r : ℝ, cMax < r → f r = 0) :
    (∫ r in Ioi (0 : ℝ), f r) = ∫ r in Ioc (0 : ℝ) cMax, f r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr0 : 0 < r
  · by_cases hrc : r ≤ cMax
    · simp [Set.indicator, hr0, hrc]
    · push Not at hrc
      simp [Set.indicator, hr0, not_le.mpr hrc, hzero r hrc]
  · simp [Set.indicator, hr0]

/-- If `b, bp` vanish on `[c1, ∞)` and `e, ep` vanish on `[c2, ∞)`, then for `0 ≤ x, y`
and `cMax = min c1 c2` (`0 ≤ cMax`), the complex `probe2KernelC` equals `probe2KernelR_trunc cMax`. -/
theorem probe2KernelC_ofReal_eq_trunc {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    {b bp e ep : ℝ → ℝ}
    (hb0 : ∀ l, c1 ≤ l → b l = 0) (hbp0 : ∀ l, c1 ≤ l → bp l = 0)
    (he0 : ∀ l, c2 ≤ l → e l = 0) (hep0 : ∀ l, c2 ≤ l → ep l = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2KernelC (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
      (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) x y =
    (probe2KernelR_trunc (min c1 c2) b bp e ep x y : ℂ) := by
  set cMax := min c1 c2
  have hcMax : 0 ≤ cMax := le_min hc1 hc2
  -- Helper: whenever cMax < r, either r ≥ c1 (so shift1DR b r = 0, shift1DR bp r = 0 on [0, ∞))
  -- or r ≥ c2 (so shift1DR e r = 0, shift1DR ep r = 0 on [0, ∞)).
  have hvan_prod : ∀ r : ℝ, cMax < r → ∀ l1 l2 : ℝ, 0 ≤ l1 → 0 ≤ l2 →
      b (r + l1) * e (r + l2) = 0 ∧ b (r + l1) * ep (r + l2) = 0 ∧
      bp (r + l1) * e (r + l2) = 0 ∧ bp (r + l1) * ep (r + l2) = 0 := by
    intro r hr l1 l2 hl1 hl2
    have hdisj : c1 < r ∨ c2 < r := min_lt_iff.mp hr
    rcases hdisj with h1 | h2
    · rw [hb0 (r + l1) (by linarith), hbp0 (r + l1) (by linarith)]; simp
    · rw [he0 (r + l2) (by linarith), hep0 (r + l2) (by linarith)]; simp
  have hvan_conv1D : ∀ r : ℝ, cMax < r → ∀ q : ℝ,
      conv1DR (shift1DR bp r) (shift1DR ep r) q = 0 ∧
      conv1DR (shift1DR bp r) (shift1DR e r) q = 0 ∧
      conv1DR (shift1DR b r) (shift1DR ep r) q = 0 := by
    intro r hr q
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold conv1DR shift1DR
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
      by_cases ha : 0 ≤ a <;> by_cases hqa : 0 ≤ q - a
      · simp only [ha, hqa, ↓reduceIte]
        have hv := hvan_prod r hr a (q - a) ha hqa
        first | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.2.1
      · simp [hqa]
      · simp [ha]
      · simp [ha]
  have hvan_H2d : ∀ r : ℝ, cMax < r → ∀ q1 q2 : ℝ, 0 ≤ q1 → 0 ≤ q2 →
      probe2H2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) q1 q2 = 0 := by
    intro r hr q1 q2 hq1 hq2
    unfold probe2H2dR shift1DR sumArg2DR conv1DxR conv1DyR
    have ht1 : e (r + q1) * bp (r + q2) = 0 := by
      have := (hvan_prod r hr q2 q1 hq2 hq1).2.2.1; linarith
    have ht2 : ep (r + q1) * b (r + q2) = 0 := by
      have := (hvan_prod r hr q2 q1 hq2 hq1).2.1; linarith
    have hcx1 : (∫ a : ℝ, (if 0 ≤ a then bp (r + a) else 0) *
        (if 0 ≤ q1 - a ∧ 0 ≤ q2 then ep (r + (q1 - a + q2)) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
      by_cases ha : 0 ≤ a <;> by_cases hq : 0 ≤ q1 - a ∧ 0 ≤ q2
      · simp only [ha, hq.1, hq.2, and_self, ↓reduceIte]
        exact (hvan_prod r hr a (q1 - a + q2) ha (by linarith [hq.1, hq.2])).2.2.2
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [ha]
      · simp [ha]
    have hcx2 : (∫ a : ℝ, (if 0 ≤ a then ep (r + a) else 0) *
        (if 0 ≤ q1 - a ∧ 0 ≤ q2 then bp (r + (q1 - a + q2)) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
      by_cases ha : 0 ≤ a <;> by_cases hq : 0 ≤ q1 - a ∧ 0 ≤ q2
      · simp only [ha, hq.1, hq.2, and_self, ↓reduceIte]
        have := (hvan_prod r hr (q1 - a + q2) a (by linarith [hq.1, hq.2]) ha).2.2.2
        rw [mul_comm]; exact this
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [ha]
      · simp [ha]
    have hcy1 : (∫ b0 : ℝ, (if 0 ≤ b0 then ep (r + b0) else 0) *
        (if 0 ≤ q1 ∧ 0 ≤ q2 - b0 then bp (r + (q1 + (q2 - b0))) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
      by_cases hb : 0 ≤ b0 <;> by_cases hq : 0 ≤ q1 ∧ 0 ≤ q2 - b0
      · simp only [hb, hq.1, hq.2, and_self, ↓reduceIte]
        have := (hvan_prod r hr (q1 + (q2 - b0)) b0 (by linarith [hq.1, hq.2]) hb).2.2.2
        rw [mul_comm]; exact this
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [hb]
      · simp [hb]
    have hcy2 : (∫ b0 : ℝ, (if 0 ≤ b0 then bp (r + b0) else 0) *
        (if 0 ≤ q1 ∧ 0 ≤ q2 - b0 then ep (r + (q1 + (q2 - b0))) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
      by_cases hb : 0 ≤ b0 <;> by_cases hq : 0 ≤ q1 ∧ 0 ≤ q2 - b0
      · simp only [hb, hq.1, hq.2, and_self, ↓reduceIte]
        exact (hvan_prod r hr b0 (q1 + (q2 - b0)) hb (by linarith [hq.1, hq.2])).2.2.2
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [hb]
      · simp [hb]
    rw [ht1, ht2, hcx1, hcx2, hcy1, hcy2]; ring
  have hvan_G2d : ∀ r : ℝ, cMax < r → ∀ q1 q2 : ℝ, 0 ≤ q1 → 0 ≤ q2 →
      probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) q1 q2 = 0 := by
    intro r hr q1 q2 hq1 hq2
    unfold probe2G2dR shift1DR sumArg2DR conv1DxR conv1DyR conv2DR
    have ht1 : e (r + q1) * b (r + q2) = 0 := by
      have := (hvan_prod r hr q2 q1 hq2 hq1).1; linarith
    have hcx : (∫ a : ℝ, (if 0 ≤ a then e (r + a) else 0) *
        (if 0 ≤ q1 - a ∧ 0 ≤ q2 then bp (r + (q1 - a + q2)) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
      by_cases ha : 0 ≤ a <;> by_cases hq : 0 ≤ q1 - a ∧ 0 ≤ q2
      · simp only [ha, hq.1, hq.2, and_self, ↓reduceIte]
        have := (hvan_prod r hr (q1 - a + q2) a (by linarith [hq.1, hq.2]) ha).2.2.1
        rw [mul_comm]; exact this
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [ha]
      · simp [ha]
    have hcy : (∫ b0 : ℝ, (if 0 ≤ b0 then b (r + b0) else 0) *
        (if 0 ≤ q1 ∧ 0 ≤ q2 - b0 then ep (r + (q1 + (q2 - b0))) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
      by_cases hb : 0 ≤ b0 <;> by_cases hq : 0 ≤ q1 ∧ 0 ≤ q2 - b0
      · simp only [hb, hq.1, hq.2, and_self, ↓reduceIte]
        exact (hvan_prod r hr b0 (q1 + (q2 - b0)) hb (by linarith [hq.1, hq.2])).2.1
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [hb]
      · simp [hb]
    have hc2 : (∫ a : ℝ, ∫ b0 : ℝ,
        (if 0 ≤ a ∧ 0 ≤ b0 then bp (r + (a + b0)) else 0) *
        (if 0 ≤ q1 - a ∧ 0 ≤ q2 - b0 then ep (r + (q1 - a + (q2 - b0))) else 0)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
      by_cases hab : 0 ≤ a ∧ 0 ≤ b0 <;> by_cases hq : 0 ≤ q1 - a ∧ 0 ≤ q2 - b0
      · simp only [hab.1, hab.2, hq.1, hq.2, and_self, ↓reduceIte]
        exact (hvan_prod r hr (a + b0) (q1 - a + (q2 - b0))
          (by linarith [hab.1, hab.2]) (by linarith [hq.1, hq.2])).2.2.2
      · simp only [hq, ↓reduceIte, mul_zero]; rfl
      · simp [hab]
      · simp [hab]
    rw [ht1, hcx, hcy, hc2]; ring
  -- Now prove each of the 4 lines equals its real truncated version:
  have hL1 : probe2Line1C (fun l => (b l : ℂ)) (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) x y =
      (probe2Line1R b e ep x y : ℂ) := by
    unfold probe2Line1C probe2Line1R
    have hD1 : probe1KernelC (fun l => (b l : ℂ)) = fun a b0 => (probe1KernelR b a b0 : ℂ) := by
      ext a b0; exact probe1KernelC_ofReal b a b0
    have hS : sumArg2D (fun l => (ep l : ℂ)) = fun a b0 => (sumArg2DR ep a b0 : ℂ) := rfl
    rw [hD1, hS, conv1Dx_ofReal, conv1Dy_ofReal, conv2D_ofReal]; push_cast; ring
  have hL2 : probe2Line2C (fun l => (bp l : ℂ)) (fun l => (ep l : ℂ)) x y =
      (probe2Line2R_trunc cMax bp ep x y : ℂ) := by
    unfold probe2Line2C probe2Line2R_trunc
    have hmc : ∀ z q : ℝ, corrMinConv1D (fun l => (bp l : ℂ)) (fun l => (ep l : ℂ)) z q =
        (corrMinConv1DR cMax bp ep z q : ℂ) := by
      intro z q
      unfold corrMinConv1D corrMinConv1DR
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        change ((min r z : ℝ) : ℂ) *
            conv1D (fun l => (shift1DR bp r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) q = _
        rw [conv1D_ofReal]; push_cast; ring
      · intro r hr
        change ((min r z : ℝ) : ℂ) *
            conv1D (fun l => (shift1DR bp r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) q = 0
        rw [conv1D_ofReal, (hvan_conv1D r hr q).1]; simp
    have hms : ∀ z q1 q2 : ℝ, 0 ≤ q1 → 0 ≤ q2 →
        corrMinSymTensor (fun l => (bp l : ℂ)) (fun l => (ep l : ℂ)) z q1 q2 =
        (corrMinSymTensorR cMax bp ep z q1 q2 : ℂ) := by
      intro z q1 q2 hq1 hq2
      unfold corrMinSymTensor corrMinSymTensorR
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_; push_cast; ring
      · intro r hr
        have h1 := (hvan_prod r hr q1 q2 hq1 hq2).2.2.2
        have h2 : ep (r + q1) * bp (r + q2) = 0 := by
          have := (hvan_prod r hr q2 q1 hq2 hq1).2.2.2; linarith
        have hsum : ((bp (r + q1) * ep (r + q2) + ep (r + q1) * bp (r + q2) : ℝ) : ℂ) = 0 := by
          rw [h1, h2]; simp
        push_cast at hsum; rw [hsum, mul_zero]
    have hint : (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensor (fun l => (bp l : ℂ)) (fun l => (ep l : ℂ)) z (x - z) (y - z) else 0) =
        ((∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensorR cMax bp ep z (x - z) (y - z) else 0 : ℝ) : ℂ) := by
      rw [ofReal_integral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
      · simp only [hz.1, hz.2.1, hz.2.2, and_self, ↓reduceIte]
        exact hms z (x - z) (y - z) hz.2.1 hz.2.2
      · simp only [hz, ↓reduceIte]; rfl
    rw [hint]
    simp only [hmc, ← ofReal_ite_zero]
    push_cast; ring
  have hL3 : probe2Line3C (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
      (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) x y =
      (probe2Line3R_trunc cMax b bp e ep x y : ℂ) := by
    unfold probe2Line3C probe2Line3R_trunc
    have htc1 : ∀ z q : ℝ, corrTailConv1D (fun l => (bp l : ℂ)) (fun l => (e l : ℂ)) z q =
        (corrTailConv1DR cMax bp e z q : ℂ) := by
      intro z q; unfold corrTailConv1D corrTailConv1DR
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          exact conv1D_ofReal (shift1DR bp r) (shift1DR e r) q
        · simp [hzr]
      · intro r hr
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          change conv1D (fun l => (shift1DR bp r l : ℂ)) (fun l => (shift1DR e r l : ℂ)) q = 0
          rw [conv1D_ofReal, (hvan_conv1D r hr q).2.1]; simp
        · simp [hzr]
    have htc2 : ∀ z q : ℝ, corrTailConv1D (fun l => (b l : ℂ)) (fun l => (ep l : ℂ)) z q =
        (corrTailConv1DR cMax b ep z q : ℂ) := by
      intro z q; unfold corrTailConv1D corrTailConv1DR
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          exact conv1D_ofReal (shift1DR b r) (shift1DR ep r) q
        · simp [hzr]
      · intro r hr
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          change conv1D (fun l => (shift1DR b r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) q = 0
          rw [conv1D_ofReal, (hvan_conv1D r hr q).2.2]; simp
        · simp [hzr]
    have hth : ∀ z q1 q2 : ℝ, 0 ≤ q1 → 0 ≤ q2 →
        corrTailH2d (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
          (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) z q1 q2 =
        (corrTailH2dR cMax b bp e ep z q1 q2 : ℂ) := by
      intro z q1 q2 hq1 hq2; unfold corrTailH2d corrTailH2dR
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          exact probe2H2dC_ofReal (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) q1 q2
        · simp [hzr]
      · intro r hr
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          change probe2H2dC (fun l => (shift1DR b r l : ℂ)) (fun l => (shift1DR bp r l : ℂ))
            (fun l => (shift1DR e r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) q1 q2 = 0
          rw [probe2H2dC_ofReal, hvan_H2d r hr q1 q2 hq1 hq2]; simp
        · simp [hzr]
    have hint : (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrTailH2d (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
            (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) z (x - z) (y - z) else 0) =
        ((∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0 : ℝ) : ℂ) := by
      rw [ofReal_integral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
      · simp only [hz.1, hz.2.1, hz.2.2, and_self, ↓reduceIte]
        exact hth z (x - z) (y - z) hz.2.1 hz.2.2
      · simp only [hz, ↓reduceIte]; rfl
    rw [hint, htc1, htc2]
    simp only [← ofReal_ite_zero]
    push_cast; ring
  have hL4 : probe2Line4C (fun l => (b l : ℂ)) (fun l => (bp l : ℂ))
      (fun l => (e l : ℂ)) (fun l => (ep l : ℂ)) x y =
      (probe2Line4R_trunc cMax b bp e ep x y : ℂ) := by
    unfold probe2Line4C probe2Line4R_trunc
    have hi1 : (∫ r : ℝ in Ioi (0 : ℝ),
        probe2G2dC (shift1D (fun l => (b l : ℂ)) r) (shift1D (fun l => (bp l : ℂ)) r)
          (shift1D (fun l => (e l : ℂ)) r) (shift1D (fun l => (ep l : ℂ)) r) x y) =
      ((∫ r : ℝ in Ioc (0 : ℝ) cMax,
        probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) x y : ℝ) : ℂ) := by
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ =>
          probe2G2dC_ofReal (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) x y
      · intro r hr
        change probe2G2dC (fun l => (shift1DR b r l : ℂ)) (fun l => (shift1DR bp r l : ℂ))
          (fun l => (shift1DR e r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) x y = 0
        rw [probe2G2dC_ofReal, hvan_G2d r hr x y hx hy]; simp
    have hi2 : (∫ r : ℝ in Ioi (0 : ℝ),
        if 0 ≤ x - r ∧ 0 ≤ y - r then
          probe2G2dC (shift1D (fun l => (b l : ℂ)) r) (shift1D (fun l => (bp l : ℂ)) r)
            (shift1D (fun l => (e l : ℂ)) r) (shift1D (fun l => (ep l : ℂ)) r) (x - r) (y - r)
        else 0) =
      ((∫ r : ℝ in Ioc (0 : ℝ) cMax,
        if 0 ≤ x - r ∧ 0 ≤ y - r then
          probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r)
        else 0 : ℝ) : ℂ) := by
      rw [ofReal_setIntegral_Ioc, setIntegral_Ioi_eq_Ioc_of_zero hcMax]
      · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hr : 0 ≤ x - r ∧ 0 ≤ y - r
        · simp only [hr.1, hr.2, and_self, ↓reduceIte]
          exact probe2G2dC_ofReal (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r)
        · simp only [hr, ↓reduceIte]; rfl
      · intro r hr
        by_cases hxy : 0 ≤ x - r ∧ 0 ≤ y - r
        · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
          change probe2G2dC (fun l => (shift1DR b r l : ℂ)) (fun l => (shift1DR bp r l : ℂ))
            (fun l => (shift1DR e r l : ℂ)) (fun l => (shift1DR ep r l : ℂ)) (x - r) (y - r) = 0
          rw [probe2G2dC_ofReal, hvan_G2d r hr (x - r) (y - r) hxy.1 hxy.2]; simp
        · simp only [hxy, ↓reduceIte]
    rw [hi1, hi2]; push_cast; ring
  unfold probe2KernelC probe2KernelR_trunc
  rw [hL1, hL2, hL3, hL4]
  push_cast; ring

theorem probe2Density_eq_trunc (P1 P2 : SmoothTruncProbe) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Density P1 P2 x y =
      probe2KernelR_trunc (min P1.cutoff P2.cutoff)
        P1.band P1.bandDeriv P2.band P2.bandDeriv x y := by
  unfold probe2Density
  simp only [hx, hy, and_self, ↓reduceIte]
  rw [probe2KernelC_ofReal_eq_trunc P1.cutoff_pos.le P2.cutoff_pos.le
    (fun l hl => P1.band_eq_zero_of_ge hl) (fun l hl => P1.bandDeriv_eq_zero_of_ge hl)
    (fun l hl => P2.band_eq_zero_of_ge hl) (fun l hl => P2.bandDeriv_eq_zero_of_ge hl) hx hy]
  exact Complex.ofReal_re _

/-! ## Section 3: `probe2H2dR` Cancellation & 1-Probe Perturbation Bound -/

/-- Exact cancellation of the `conv1Dx`/`conv1Dy` terms in `probe2H2dR` for identical probes. -/
lemma probe2H2dR_self (b bp : ℝ → ℝ) (q1 q2 : ℝ) :
    probe2H2dR b bp b bp q1 q2 =
      -(1 / 2 : ℝ) * (b q1 * bp q2 + bp q1 * b q2) := by
  unfold probe2H2dR; ring

/-- Exact cancellation of the `conv1Dx`/`conv1Dy` terms in the symmetrized pair `(P1, P2) + (P2, P1)`. -/
lemma probe2H2dR_symm_add (b bp e ep : ℝ → ℝ) (q1 q2 : ℝ) :
    probe2H2dR b bp e ep q1 q2 + probe2H2dR e ep b bp q1 q2 =
      -(1 / 2 : ℝ) * (e q1 * bp q2 + ep q1 * b q2 + b q1 * ep q2 + bp q1 * e q2) := by
  unfold probe2H2dR; ring

/-- Pointwise 1-probe perturbation bound on `[0, α]^2` from a global `[0, L]` bound (`2 * α ≤ L`). -/
theorem abs_probe1Density_sub_le (P : SmoothTruncProbe) {α L eps : ℝ}
    (hL : 2 * α ≤ L) {b_p : ℝ → ℝ}
    (hb : ∀ l ∈ Icc 0 L, |P.band l - b_p l| ≤ eps)
    {x y : ℝ} (hx : x ∈ Icc 0 α) (hy : y ∈ Icc 0 α) :
    |probe1Density P x y - probe1KernelR b_p x y| ≤ eps := by
  unfold probe1Density probe1KernelR
  have h1 : |x - y| ∈ Icc 0 L := ⟨abs_nonneg _, by
    have : |x - y| ≤ α := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    linarith [hx.1, hx.2]⟩
  have h2 : x + y ∈ Icc 0 L := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have heq : ((1 / 2 : ℝ) * P.band |x - y| + (1 / 2 : ℝ) * P.band (x + y)) -
      ((1 / 2 : ℝ) * b_p |x - y| + (1 / 2 : ℝ) * b_p (x + y)) =
      (1 / 2 : ℝ) * (P.band |x - y| - b_p |x - y|) + (1 / 2 : ℝ) * (P.band (x + y) - b_p (x + y)) := by
    ring
  rw [heq]
  calc |(1 / 2 : ℝ) * (P.band |x - y| - b_p |x - y|) + (1 / 2 : ℝ) * (P.band (x + y) - b_p (x + y))|
      ≤ |(1 / 2 : ℝ) * (P.band |x - y| - b_p |x - y|)| +
          |(1 / 2 : ℝ) * (P.band (x + y) - b_p (x + y))| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |P.band |x - y| - b_p (|x - y|)| +
          (1 / 2 : ℝ) * |P.band (x + y) - b_p (x + y)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * eps + (1 / 2 : ℝ) * eps := by linarith [hb _ h1, hb _ h2]
    _ = eps := by ring

/-! ## Section 4: `L¹` + `sup` Pointwise Perturbation Bound for `probe2KernelR_trunc` -/

private lemma integral_ite_Icc {a b : ℝ} (f : ℝ → ℝ) :
    (∫ t : ℝ, if a ≤ t ∧ t ≤ b then f t else 0) = ∫ t in Icc a b, f t := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : a ≤ t ∧ t ≤ b
  · simp [Set.indicator, Set.mem_Icc, ht]
  · simp [Set.indicator, Set.mem_Icc, ht]

private lemma setIntegral_Ioc_eq_Icc {a b : ℝ} (f : ℝ → ℝ) :
    (∫ t in Ioc a b, f t) = ∫ t in Icc a b, f t :=
  setIntegral_congr_set Ioc_ae_eq_Icc

private lemma abs_integral_le_integral_abs {μ : Measure ℝ} (f : ℝ → ℝ) :
    |∫ t, f t ∂μ| ≤ ∫ t, |f t| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma continuous_setIntegral_Icc {a b : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun x : ℝ => ∫ t in Icc a b, F x t) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hcomp : IsCompact (Icc (x0 - 1) (x0 + 1) ×ˢ Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  have hmem : Icc (x0 - 1) (x0 + 1) ∈ nhds x0 :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated (μ := volume.restrict (Icc a b))
    (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hmem] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hC (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
  · exact integrableOn_const (by simp [Real.volume_Icc])
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    exact (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma continuous_setIntegral_Ioc_ite_le {cMax : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun z : ℝ => ∫ r in Ioc (0 : ℝ) cMax, if r ≤ z then F z r else 0) := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hcomp : IsCompact (Icc (z0 - 1) (z0 + 1) ×ˢ Icc (0 : ℝ) cMax) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  have hmem : Icc (z0 - 1) (z0 + 1) ∈ nhds z0 :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) cMax))
    (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    have hcont : Continuous (fun r => F z r) := hF.comp (continuous_const.prodMk continuous_id)
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_Iic (a := z))).congr
      (Filter.Eventually.of_forall fun r => by by_cases h : r ≤ z <;> simp [Set.indicator, Set.mem_Iic, h])
  · filter_upwards [hmem] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hrz : r ≤ z
    · simp only [hrz, ↓reduceIte]
      exact (hC (z, r) ⟨hz, ⟨hr.1.le, hr.2⟩⟩).trans (le_max_left _ _)
    · simp only [hrz, ↓reduceIte, norm_zero]
      exact le_max_right _ _
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · have hne : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) cMax), r ≠ z0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z0)] with r hr _
      exact hr
    filter_upwards [hne] with r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hev : (fun z => if r ≤ z then F z r else 0) =ᶠ[nhds z0] fun z => F z r := by
        filter_upwards [Ioi_mem_nhds hlt] with z hz
        simp [le_of_lt (Set.mem_Ioi.mp hz)]
      exact ((hF.comp (continuous_id.prodMk continuous_const)).continuousAt).congr hev.symm
    · have hev : (fun z => if r ≤ z then F z r else 0) =ᶠ[nhds z0] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hgt] with z hz
        simp [not_le.mpr (Set.mem_Iio.mp hz)]
      exact continuousAt_const.congr hev.symm

private lemma continuous_setIntegral_Ioc_ite_lt {cMax : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun z : ℝ => ∫ r in Ioc (0 : ℝ) cMax, if z < r then F z r else 0) := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hcomp : IsCompact (Icc (z0 - 1) (z0 + 1) ×ˢ Icc (0 : ℝ) cMax) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  have hmem : Icc (z0 - 1) (z0 + 1) ∈ nhds z0 :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) cMax))
    (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    have hcont : Continuous (fun r => F z r) := hF.comp (continuous_const.prodMk continuous_id)
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_Ioi (a := z))).congr
      (Filter.Eventually.of_forall fun r => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h])
  · filter_upwards [hmem] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hzr : z < r
    · simp only [hzr, ↓reduceIte]
      exact (hC (z, r) ⟨hz, ⟨hr.1.le, hr.2⟩⟩).trans (le_max_left _ _)
    · simp only [hzr, ↓reduceIte, norm_zero]
      exact le_max_right _ _
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · have hne : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) cMax), r ≠ z0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z0)] with r hr _
      exact hr
    filter_upwards [hne] with r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hev : (fun z => if z < r then F z r else 0) =ᶠ[nhds z0] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hlt] with z hz
        simp [not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hz))]
      exact continuousAt_const.congr hev.symm
    · have hev : (fun z => if z < r then F z r else 0) =ᶠ[nhds z0] fun z => F z r := by
        filter_upwards [Iio_mem_nhds hgt] with z hz
        simp [Set.mem_Iio.mp hz]
      exact ((hF.comp (continuous_id.prodMk continuous_const)).continuousAt).congr hev.symm

private lemma continuous_setIntegral_Icc_var {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
    {F : X → ℝ → ℝ} (hF : Continuous (fun p : X × ℝ => F p.1 p.2))
    {g : X → ℝ} (hg : Continuous g) :
    Continuous (fun x : X => ∫ t in Icc (0 : ℝ) (g x), F x t) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x0
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hg.continuousOn
  set B := max M 0 + 1
  have hcomp : IsCompact (K ×ˢ Icc (0 : ℝ) B) := hK_comp.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  have heq : ∀ x ∈ K,
      (∫ t in Icc (0 : ℝ) (g x), F x t) =
        ∫ t in Icc (0 : ℝ) B, if t ≤ g x then F x t else 0 := by
    intro x hx
    have hgx : g x ≤ B := by
      have := (le_abs_self (g x)).trans (hM x hx)
      linarith [le_max_left M 0]
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht0 : 0 ≤ t
    · by_cases htg : t ≤ g x
      · have htB : t ≤ B := htg.trans hgx
        simp [Set.indicator, Set.mem_Icc, ht0, htg, htB]
      · simp [Set.indicator, Set.mem_Icc, ht0, htg]
    · simp [Set.indicator, Set.mem_Icc, ht0]
  refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem hK_mem (fun x hx => (heq x hx).symm))
  refine continuousAt_of_dominated (μ := volume.restrict (Icc (0 : ℝ) B))
    (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    have hcont : Continuous (fun t => F x t) := hF.comp (continuous_const.prodMk continuous_id)
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_Iic (a := g x))).congr
      (Filter.Eventually.of_forall fun t => by by_cases h : t ≤ g x <;> simp [Set.indicator, Set.mem_Iic, h])
  · filter_upwards [hK_mem] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases htg : t ≤ g x
    · simp only [htg, ↓reduceIte]
      exact (hC (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
    · simp only [htg, ↓reduceIte, norm_zero]
      exact le_max_right _ _
  · exact integrableOn_const (by simp [Real.volume_Icc])
  · have hne : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) B), t ≠ g x0 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (g x0))] with t ht _
      exact ht
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : (fun x => if t ≤ g x then F x t else 0) =ᶠ[nhds x0] fun x => F x t := by
        filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hlt)] with x hx
        simp [le_of_lt hx]
      exact ((hF.comp (continuous_id.prodMk continuous_const)).continuousAt).congr hev.symm
    · have hev : (fun x => if t ≤ g x then F x t else 0) =ᶠ[nhds x0] fun _ => 0 := by
        filter_upwards [hg.continuousAt.eventually (Iio_mem_nhds hgt)] with x hx
        simp [not_le.mpr hx]
      exact continuousAt_const.congr hev.symm

private lemma setIntegral_abs_shift_le {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {a b s : ℝ} (ha : 0 ≤ s + a) (hb : s + b ≤ L) :
    (∫ t in Icc a b, |f (s + t)|) ≤ ∫ u in Icc 0 L, |f u| := by
  have heq : (∫ t in Icc a b, |f (s + t)|) = ∫ u in Icc (s + a) (s + b), |f u| := by
    have h1 := MeasureTheory.integral_add_left_eq_self
      (fun u => Set.indicator (Icc (s + a) (s + b)) (fun u => |f u|) u) (μ := volume) s
    rw [integral_indicator measurableSet_Icc] at h1
    rw [← h1, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Icc a b
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show s + t ∈ Icc (s + a) (s + b) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show s + t ∉ Icc (s + a) (s + b) from fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)]
  rw [heq]
  refine setIntegral_mono_set hf.abs.integrableOn_Icc
    (Filter.Eventually.of_forall fun u => abs_nonneg _)
    (Filter.Eventually.of_forall fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)

private lemma setIntegral_abs_sub_le {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {a b s : ℝ} (ha : 0 ≤ s - b) (hb : s - a ≤ L) :
    (∫ t in Icc a b, |f (s - t)|) ≤ ∫ u in Icc 0 L, |f u| := by
  have heq : (∫ t in Icc a b, |f (s - t)|) = ∫ u in Icc (s - b) (s - a), |f u| := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun u => Set.indicator (Icc (s - b) (s - a)) (fun u => |f u|) u) (μ := volume) s
    rw [integral_indicator measurableSet_Icc] at h1
    rw [← h1, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Icc a b
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show s - t ∈ Icc (s - b) (s - a) from ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show s - t ∉ Icc (s - b) (s - a) from fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩)]
  rw [heq]
  refine setIntegral_mono_set hf.abs.integrableOn_Icc
    (Filter.Eventually.of_forall fun u => abs_nonneg _)
    (Filter.Eventually.of_forall fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)

private lemma setIntegral_Icc_reflect {a b s : ℝ} (f : ℝ → ℝ) :
    (∫ t in Icc a b, f (s - t)) = ∫ u in Icc (s - b) (s - a), f u := by
  have h1 := MeasureTheory.integral_sub_left_eq_self
    (fun u => Set.indicator (Icc (s - b) (s - a)) f u) (μ := volume) s
  rw [integral_indicator measurableSet_Icc] at h1
  rw [← h1, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Icc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show s - t ∈ Icc (s - b) (s - a) from ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show s - t ∉ Icc (s - b) (s - a) from fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩)]

private lemma abs_setIntegral_Icc_add_add_sub_le {L eu ev Lv Lu' : ℝ}
    {u v u' v' : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : Continuous u') (hv' : Continuous v')
    (heu : ∀ l ∈ Icc 0 L, |u l - u' l| ≤ eu) (hev : ∀ l ∈ Icc 0 L, |v l - v' l| ≤ ev)
    (hLv : (∫ l in Icc 0 L, |v l|) ≤ Lv) (hLu' : (∫ l in Icc 0 L, |u' l|) ≤ Lu')
    (heu0 : 0 ≤ eu) (hev0 : 0 ≤ ev)
    {a b s1 s2 : ℝ} (ha1 : 0 ≤ s1 + a) (hb1 : s1 + b ≤ L) (ha2 : 0 ≤ s2 + a) (hb2 : s2 + b ≤ L) :
    |(∫ t in Icc a b, u (s1 + t) * v (s2 + t)) -
      (∫ t in Icc a b, u' (s1 + t) * v' (s2 + t))| ≤ eu * Lv + Lu' * ev := by
  have hint1 : IntegrableOn (fun t => u (s1 + t) * v (s2 + t)) (Icc a b) :=
    ((hu.comp (continuous_const.add continuous_id)).mul (hv.comp (continuous_const.add continuous_id))).integrableOn_Icc
  have hint2 : IntegrableOn (fun t => u' (s1 + t) * v' (s2 + t)) (Icc a b) :=
    ((hu'.comp (continuous_const.add continuous_id)).mul (hv'.comp (continuous_const.add continuous_id))).integrableOn_Icc
  have hdom1 : IntegrableOn (fun t => eu * |v (s2 + t)|) (Icc a b) :=
    (continuous_const.mul (hv.comp (continuous_const.add continuous_id)).abs).integrableOn_Icc
  have hdom2 : IntegrableOn (fun t => |u' (s1 + t)| * ev) (Icc a b) :=
    ((hu'.comp (continuous_const.add continuous_id)).abs.mul continuous_const).integrableOn_Icc
  rw [← integral_sub hint1 hint2]
  calc |∫ t in Icc a b, (u (s1 + t) * v (s2 + t) - u' (s1 + t) * v' (s2 + t))|
      ≤ ∫ t in Icc a b, |u (s1 + t) * v (s2 + t) - u' (s1 + t) * v' (s2 + t)| :=
        abs_integral_le_integral_abs _
    _ ≤ ∫ t in Icc a b, (eu * |v (s2 + t)| + |u' (s1 + t)| * ev) := by
        refine setIntegral_mono_on (hint1.sub hint2).abs (hdom1.add hdom2) measurableSet_Icc fun t ht => ?_
        have h1 : s1 + t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 : s2 + t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |u (s1 + t) * v (s2 + t) - u' (s1 + t) * v' (s2 + t)|
            = |(u (s1 + t) - u' (s1 + t)) * v (s2 + t) + u' (s1 + t) * (v (s2 + t) - v' (s2 + t))| := by ring_nf
          _ ≤ |(u (s1 + t) - u' (s1 + t)) * v (s2 + t)| + |u' (s1 + t) * (v (s2 + t) - v' (s2 + t))| :=
              abs_add_le _ _
          _ = |u (s1 + t) - u' (s1 + t)| * |v (s2 + t)| + |u' (s1 + t)| * |v (s2 + t) - v' (s2 + t)| := by
              rw [abs_mul, abs_mul]
          _ ≤ eu * |v (s2 + t)| + |u' (s1 + t)| * ev := by
              gcongr
              · exact heu _ h1
              · exact hev _ h2
    _ = eu * (∫ t in Icc a b, |v (s2 + t)|) + (∫ t in Icc a b, |u' (s1 + t)|) * ev := by
        rw [integral_add hdom1 hdom2, integral_const_mul, integral_mul_const]
    _ ≤ eu * Lv + Lu' * ev := by
        gcongr
        · exact (setIntegral_abs_shift_le hv ha2 hb2).trans hLv
        · exact (setIntegral_abs_shift_le hu' ha1 hb1).trans hLu'

private lemma abs_setIntegral_Icc_add_sub_sub_le {L eu ev Lv Lu' : ℝ}
    {u v u' v' : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : Continuous u') (hv' : Continuous v')
    (heu : ∀ l ∈ Icc 0 L, |u l - u' l| ≤ eu) (hev : ∀ l ∈ Icc 0 L, |v l - v' l| ≤ ev)
    (hLv : (∫ l in Icc 0 L, |v l|) ≤ Lv) (hLu' : (∫ l in Icc 0 L, |u' l|) ≤ Lu')
    (heu0 : 0 ≤ eu) (hev0 : 0 ≤ ev)
    {a b s1 s2 : ℝ} (ha1 : 0 ≤ s1 + a) (hb1 : s1 + b ≤ L) (ha2 : 0 ≤ s2 - b) (hb2 : s2 - a ≤ L) :
    |(∫ t in Icc a b, u (s1 + t) * v (s2 - t)) -
      (∫ t in Icc a b, u' (s1 + t) * v' (s2 - t))| ≤ eu * Lv + Lu' * ev := by
  have hint1 : IntegrableOn (fun t => u (s1 + t) * v (s2 - t)) (Icc a b) :=
    ((hu.comp (continuous_const.add continuous_id)).mul (hv.comp (continuous_const.sub continuous_id))).integrableOn_Icc
  have hint2 : IntegrableOn (fun t => u' (s1 + t) * v' (s2 - t)) (Icc a b) :=
    ((hu'.comp (continuous_const.add continuous_id)).mul (hv'.comp (continuous_const.sub continuous_id))).integrableOn_Icc
  have hdom1 : IntegrableOn (fun t => eu * |v (s2 - t)|) (Icc a b) :=
    (continuous_const.mul (hv.comp (continuous_const.sub continuous_id)).abs).integrableOn_Icc
  have hdom2 : IntegrableOn (fun t => |u' (s1 + t)| * ev) (Icc a b) :=
    ((hu'.comp (continuous_const.add continuous_id)).abs.mul continuous_const).integrableOn_Icc
  rw [← integral_sub hint1 hint2]
  calc |∫ t in Icc a b, (u (s1 + t) * v (s2 - t) - u' (s1 + t) * v' (s2 - t))|
      ≤ ∫ t in Icc a b, |u (s1 + t) * v (s2 - t) - u' (s1 + t) * v' (s2 - t)| :=
        abs_integral_le_integral_abs _
    _ ≤ ∫ t in Icc a b, (eu * |v (s2 - t)| + |u' (s1 + t)| * ev) := by
        refine setIntegral_mono_on (hint1.sub hint2).abs (hdom1.add hdom2) measurableSet_Icc fun t ht => ?_
        have h1 : s1 + t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 : s2 - t ∈ Icc 0 L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        calc |u (s1 + t) * v (s2 - t) - u' (s1 + t) * v' (s2 - t)|
            = |(u (s1 + t) - u' (s1 + t)) * v (s2 - t) + u' (s1 + t) * (v (s2 - t) - v' (s2 - t))| := by ring_nf
          _ ≤ |(u (s1 + t) - u' (s1 + t)) * v (s2 - t)| + |u' (s1 + t) * (v (s2 - t) - v' (s2 - t))| :=
              abs_add_le _ _
          _ = |u (s1 + t) - u' (s1 + t)| * |v (s2 - t)| + |u' (s1 + t)| * |v (s2 - t) - v' (s2 - t)| := by
              rw [abs_mul, abs_mul]
          _ ≤ eu * |v (s2 - t)| + |u' (s1 + t)| * ev := by
              gcongr
              · exact heu _ h1
              · exact hev _ h2
    _ = eu * (∫ t in Icc a b, |v (s2 - t)|) + (∫ t in Icc a b, |u' (s1 + t)|) * ev := by
        rw [integral_add hdom1 hdom2, integral_const_mul, integral_mul_const]
    _ ≤ eu * Lv + Lu' * ev := by
        gcongr
        · exact (setIntegral_abs_sub_le hv ha2 hb2).trans hLv
        · exact (setIntegral_abs_shift_le hu' ha1 hb1).trans hLu'

/-- Perturbation bound for `∫ t in Icc 0 q, v (s + t) * u |c - t|` (splitting at `t = c`). -/
private lemma abs_setIntegral_Icc_abs_sub_le {L eu ev Lv Lu' : ℝ}
    {u v u' v' : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : Continuous u') (hv' : Continuous v')
    (heu : ∀ l ∈ Icc 0 L, |u l - u' l| ≤ eu) (hev : ∀ l ∈ Icc 0 L, |v l - v' l| ≤ ev)
    (hLv : (∫ l in Icc 0 L, |v l|) ≤ Lv) (hLu' : (∫ l in Icc 0 L, |u' l|) ≤ Lu')
    (heu0 : 0 ≤ eu) (hev0 : 0 ≤ ev)
    {q s c : ℝ} (hq : 0 ≤ q) (hs0 : 0 ≤ s) (hsq : s + q ≤ L)
    (hc1 : |c| ≤ L) (hc2 : |c - q| ≤ L) :
    |(∫ t in Icc (0 : ℝ) q, v (s + t) * u |c - t|) -
      (∫ t in Icc (0 : ℝ) q, v' (s + t) * u' |c - t|)| ≤ 2 * (eu * Lv + Lu' * ev) := by
  set m := min q (max 0 c)
  have hm0 : 0 ≤ m := le_min hq (le_max_left 0 c)
  have hmq : m ≤ q := min_le_left q (max 0 c)
  have hsplit : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ t in Icc (0 : ℝ) q, f t) = (∫ t in Icc (0 : ℝ) m, f t) + ∫ t in Icc m q, f t := by
    intro f hf
    rw [← setIntegral_Ioc_eq_Icc, ← setIntegral_Ioc_eq_Icc, ← setIntegral_Ioc_eq_Icc]
    have hunion : Ioc (0 : ℝ) q = Ioc (0 : ℝ) m ∪ Ioc m q := (Set.Ioc_union_Ioc_eq_Ioc hm0 hmq).symm
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hf.integrableOn_Ioc hf.integrableOn_Ioc]
  have hcont : ∀ (a b : ℝ → ℝ), Continuous a → Continuous b →
      Continuous (fun t => b (s + t) * a |c - t|) := by
    intro a b ha hb
    exact (hb.comp (continuous_const.add continuous_id)).mul
      (ha.comp (continuous_const.sub continuous_id).abs)
  rw [hsplit _ (hcont u v hu hv), hsplit _ (hcont u' v' hu' hv')]
  -- Left piece [0, m]: for t ∈ [0, m], if m > 0 then c ≥ m ≥ t so |c - t| = c - t
  have hLv0 : 0 ≤ Lv := (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _).trans hLv
  have hLu'0 : 0 ≤ Lu' := (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _).trans hLu'
  have hL_piece : |(∫ t in Icc (0 : ℝ) m, v (s + t) * u |c - t|) -
      (∫ t in Icc (0 : ℝ) m, v' (s + t) * u' |c - t|)| ≤ eu * Lv + Lu' * ev := by
    by_cases hmc : m = 0
    · rw [hmc, ← setIntegral_Ioc_eq_Icc (fun t => v (s + t) * u |c - t|), ← setIntegral_Ioc_eq_Icc (fun t => v' (s + t) * u' |c - t|), Set.Ioc_self]; simp; positivity
    · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmc)
      have hmc_le : m ≤ c := by
        have h1 : m ≤ max 0 c := min_le_right q (max 0 c)
        rcases le_total 0 c with h0c | hc0
        · simpa [max_eq_right h0c] using h1
        · rw [max_eq_left hc0] at h1; linarith
      have heq_l : ∀ (a b : ℝ → ℝ),
          (∫ t in Icc (0 : ℝ) m, b (s + t) * a |c - t|) =
            ∫ w in Icc (c - m) c, a (0 + w) * b ((s + c) - w) := by
        intro a b
        have h1 : (∫ t in Icc (0 : ℝ) m, b (s + t) * a |c - t|) =
            ∫ t in Icc (0 : ℝ) m, a (c - t) * b (s + t) := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          rw [abs_of_nonneg (by linarith [ht.2, hmc_le]), mul_comm]
        rw [h1]
        have h2 := setIntegral_Icc_reflect (a := 0) (b := m) (s := c) (fun w => a w * b ((s + c) - w))
        simp only [sub_zero] at h2
        simp only [zero_add]
        rw [← h2]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have : s + c - (c - t) = s + t := by ring
        rw [this]
      rw [heq_l u v, heq_l u' v']
      have hc0 : 0 ≤ c := by linarith
      have hcL : c ≤ L := by linarith [abs_of_nonneg hc0]
      exact abs_setIntegral_Icc_add_sub_sub_le hu hv hu' hv' heu hev hLv hLu' heu0 hev0
        (by linarith) (by linarith) (by linarith) (by linarith)
  -- Right piece [m, q]: for t ∈ [m, q], if m < q then m = max 0 c ≥ c so |c - t| = t - c
  have hR_piece : |(∫ t in Icc m q, v (s + t) * u |c - t|) -
      (∫ t in Icc m q, v' (s + t) * u' |c - t|)| ≤ eu * Lv + Lu' * ev := by
    by_cases hmq_eq : m = q
    · rw [hmq_eq, ← setIntegral_Ioc_eq_Icc (fun t => v (s + t) * u |c - t|), ← setIntegral_Ioc_eq_Icc (fun t => v' (s + t) * u' |c - t|), Set.Ioc_self]; simp; positivity
    · have hmq_lt : m < q := lt_of_le_of_ne hmq hmq_eq
      have hcm : c ≤ m := by
        have : m = max 0 c := min_eq_right (by
          by_contra hlt; push Not at hlt; dsimp only [m] at hmq_lt; rw [min_eq_left hlt.le] at hmq_lt; exact lt_irrefl _ hmq_lt)
        rw [this]; exact le_max_right 0 c
      have heq_r : ∀ (a b : ℝ → ℝ),
          (∫ t in Icc m q, b (s + t) * a |c - t|) =
            ∫ t in Icc m q, a ((-c) + t) * b (s + t) := by
        intro a b
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [abs_of_nonpos (by linarith [ht.1, hcm]), mul_comm]
        congr 2; ring
      rw [heq_r u v, heq_r u' v']
      have hcqL : q - c ≤ L := by
        have h1 : 0 ≤ q - c := by linarith
        have : |c - q| = q - c := by rw [abs_sub_comm, abs_of_nonneg h1]
        linarith
      exact abs_setIntegral_Icc_add_add_sub_le hu hv hu' hv' heu hev hLv hLu' heu0 hev0
        (by linarith) (by linarith) (by linarith) (by linarith)
  have hsp : ∀ a1 a2 b1 b2 : ℝ, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := fun _ _ _ _ => by ring
  rw [hsp]
  exact (abs_add_le _ _).trans (by linarith)

private lemma conv1DR_shift_eq_Icc (u v : ℝ → ℝ) (r q : ℝ) :
    conv1DR (shift1DR u r) (shift1DR v r) q = ∫ a in Icc (0 : ℝ) q, u (r + a) * v (r + q - a) := by
  unfold conv1DR shift1DR
  rw [← integral_ite_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : 0 ≤ a ∧ a ≤ q
  · have hqa : 0 ≤ q - a := by linarith [ha.2]
    simp only [ha.1, ha.2, hqa, and_self, ↓reduceIte]
    ring_nf
  · by_cases h1 : 0 ≤ a
    · have h2 : ¬(a ≤ q) := fun h => ha ⟨h1, h⟩
      have hqa : ¬(0 ≤ q - a) := fun h => h2 (by linarith)
      simp only [h1, h2, hqa, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]

private lemma conv1DxR_shift_eq_Icc (u v : ℝ → ℝ) (r q1 q2 : ℝ) (hq2 : 0 ≤ q2) :
    conv1DxR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ a in Icc (0 : ℝ) q1, u (r + a) * v (r + q1 + q2 - a) := by
  unfold conv1DxR shift1DR sumArg2DR
  rw [← integral_ite_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : 0 ≤ a ∧ a ≤ q1
  · have hqa : 0 ≤ q1 - a := by linarith [ha.2]
    simp only [ha.1, ha.2, hqa, hq2, and_self, ↓reduceIte]
    ring_nf
  · by_cases h1 : 0 ≤ a
    · have h2 : ¬(a ≤ q1) := fun h => ha ⟨h1, h⟩
      have hqa : ¬(0 ≤ q1 - a ∧ 0 ≤ q2) := fun h => h2 (by linarith [h.1])
      simp only [h1, h2, hqa, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]

private lemma conv1DyR_shift_eq_Icc (u v : ℝ → ℝ) (r q1 q2 : ℝ) (hq1 : 0 ≤ q1) :
    conv1DyR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ b in Icc (0 : ℝ) q2, u (r + b) * v (r + q1 + q2 - b) := by
  unfold conv1DyR shift1DR sumArg2DR
  rw [← integral_ite_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  by_cases hb : 0 ≤ b ∧ b ≤ q2
  · have hqb : 0 ≤ q2 - b := by linarith [hb.2]
    simp only [hb.1, hb.2, hqb, hq1, and_self, ↓reduceIte]
    ring_nf
  · by_cases h1 : 0 ≤ b
    · have h2 : ¬(b ≤ q2) := fun h => hb ⟨h1, h⟩
      have hqb : ¬(0 ≤ q1 ∧ 0 ≤ q2 - b) := fun h => h2 (by linarith [h.2])
      simp only [h1, h2, hqb, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]

private lemma conv2DR_shift_eq_Icc (u v : ℝ → ℝ) (r q1 q2 : ℝ) :
    conv2DR (sumArg2DR (shift1DR u r)) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ a in Icc (0 : ℝ) q1, ∫ b in Icc (0 : ℝ) q2, u (r + a + b) * v (r + q1 + q2 - a - b) := by
  unfold conv2DR shift1DR sumArg2DR
  rw [← integral_ite_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : 0 ≤ a ∧ a ≤ q1
  · simp only [ha.1, ha.2, and_self, ↓reduceIte]
    rw [← integral_ite_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    by_cases hb : 0 ≤ b ∧ b ≤ q2
    · have hqa : 0 ≤ q1 - a := by linarith [ha.2]
      have hqb : 0 ≤ q2 - b := by linarith [hb.2]
      simp only [hb.1, hb.2, hqa, hqb, and_self, ↓reduceIte]
      ring_nf
    · by_cases hb1 : 0 ≤ b
      · have hb2 : ¬(b ≤ q2) := fun h => hb ⟨hb1, h⟩
        have hqb : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b) := fun h => hb2 (by linarith [h.2])
        simp only [hb1, hb2, hqb, and_false, ↓reduceIte, mul_zero]
      · simp only [hb1, and_false, false_and, ↓reduceIte, zero_mul]
  · simp only [ha, ↓reduceIte]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
    by_cases h1 : 0 ≤ a
    · have hqa : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b) := fun h => ha ⟨h1, by linarith [h.1]⟩
      simp only [hqa, ↓reduceIte, mul_zero]; rfl
    · have hab : ¬(0 ≤ a ∧ 0 ≤ b) := fun h => h1 h.1
      simp only [hab, ↓reduceIte, zero_mul]; rfl

private lemma abs_setIntegral_Ioc_sub_le_const {cMax M : ℝ} (hc : 0 ≤ cMax) (_hM : 0 ≤ M)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc (0 : ℝ) cMax))
    (hg : IntegrableOn g (Ioc (0 : ℝ) cMax))
    (hfg : ∀ r ∈ Ioc (0 : ℝ) cMax, |f r - g r| ≤ M) :
    |(∫ r in Ioc (0 : ℝ) cMax, f r) - (∫ r in Ioc (0 : ℝ) cMax, g r)| ≤ cMax * M := by
  rw [← integral_sub hf hg]
  calc |∫ r in Ioc (0 : ℝ) cMax, (f r - g r)|
      ≤ ∫ r in Ioc (0 : ℝ) cMax, |f r - g r| := abs_integral_le_integral_abs _
    _ ≤ ∫ _ in Ioc (0 : ℝ) cMax, M :=
        setIntegral_mono_on (hf.sub hg).abs (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc hfg
    _ = cMax * M := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc, sub_zero]

private lemma abs_setIntegral_Icc_sub_le_const {m M : ℝ} (hm : 0 ≤ m) (_hM : 0 ≤ M)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc (0 : ℝ) m))
    (hg : IntegrableOn g (Icc (0 : ℝ) m))
    (hfg : ∀ z ∈ Icc (0 : ℝ) m, |f z - g z| ≤ M) :
    |(∫ z in Icc (0 : ℝ) m, f z) - (∫ z in Icc (0 : ℝ) m, g z)| ≤ m * M := by
  rw [← integral_sub hf hg]
  calc |∫ z in Icc (0 : ℝ) m, (f z - g z)|
      ≤ ∫ z in Icc (0 : ℝ) m, |f z - g z| := abs_integral_le_integral_abs _
    _ ≤ ∫ _ in Icc (0 : ℝ) m, M :=
        setIntegral_mono_on (hf.sub hg).abs (integrableOn_const (by simp [Real.volume_Icc]))
          measurableSet_Icc hfg
    _ = m * M := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hm, sub_zero]

set_option maxHeartbeats 600000 in
/-- Unified `L¹` + `sup` pointwise perturbation bound for `probe2KernelR_trunc` on `[0, α]^2`. -/
theorem abs_probe2KernelR_trunc_sub_le
    {α cMax L : ℝ} (hα : 0 ≤ α) (hcMax : 0 ≤ cMax) (hL : 2 * α + cMax ≤ L)
    {b bp e ep b' bp' e' ep' : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    (hb' : Continuous b') (hbp' : Continuous bp') (he' : Continuous e') (hep' : Continuous ep')
    {eb ebp ee eep Me Mb' Le Lep Lb' Lbp' : ℝ}
    (heb0 : 0 ≤ eb) (hebp0 : 0 ≤ ebp) (hee0 : 0 ≤ ee) (heep0 : 0 ≤ eep)
    (hMe0 : 0 ≤ Me) (hMb'0 : 0 ≤ Mb')
    (hLe0 : 0 ≤ Le) (hLep0 : 0 ≤ Lep) (hLb'0 : 0 ≤ Lb') (hLbp'0 : 0 ≤ Lbp')
    (hdb : ∀ l ∈ Icc 0 L, |b l - b' l| ≤ eb)
    (hdbp : ∀ l ∈ Icc 0 L, |bp l - bp' l| ≤ ebp)
    (hde : ∀ l ∈ Icc 0 L, |e l - e' l| ≤ ee)
    (hdep : ∀ l ∈ Icc 0 L, |ep l - ep' l| ≤ eep)
    (hMe : ∀ l ∈ Icc 0 L, |e l| ≤ Me)
    (hMb' : ∀ l ∈ Icc 0 L, |b' l| ≤ Mb')
    (hLe : (∫ l in Icc 0 L, |e l|) ≤ Le)
    (hLep : (∫ l in Icc 0 L, |ep l|) ≤ Lep)
    (hLb' : (∫ l in Icc 0 L, |b' l|) ≤ Lb')
    (hLbp' : (∫ l in Icc 0 L, |bp' l|) ≤ Lbp')
    {x y : ℝ} (hx : x ∈ Icc 0 α) (hy : y ∈ Icc 0 α) :
    |probe2KernelR_trunc cMax b bp e ep x y -
      probe2KernelR_trunc cMax b' bp' e' ep' x y| ≤
      cMax * (eb * Me + Mb' * ee) +
      4 * (eb * Le + Lb' * ee) +
      ((3 / 2 : ℝ) * cMax + 2 * α) * (eb * Lep + Lb' * eep) +
      ((3 / 2 : ℝ) * cMax + (1 / 2 : ℝ) * α) * (ebp * Le + Lbp' * ee) +
      ((1 / 4 : ℝ) * cMax * α + (1 / 2 : ℝ) * α ^ 2 + (3 / 2 : ℝ) * α * cMax) * (ebp * Lep + Lbp' * eep) := by
  set P_be := eb * Me + Mb' * ee
  set C_be := eb * Le + Lb' * ee
  set C_bep := eb * Lep + Lb' * eep
  set C_bpe := ebp * Le + Lbp' * ee
  set C_bpep := ebp * Lep + Lbp' * eep
  have hP_be0 : 0 ≤ P_be := by positivity
  have hC_be0 : 0 ≤ C_be := by positivity
  have hC_bep0 : 0 ≤ C_bep := by positivity
  have hC_bpe0 : 0 ≤ C_bpe := by positivity
  have hC_bpep0 : 0 ≤ C_bpep := by positivity
  have hxy_sum : 0 ≤ x + y ∧ x + y ≤ 2 * α := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hxy_diff : 0 ≤ |x - y| ∧ |x - y| ≤ α :=
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩⟩
  have hm0 : 0 ≤ min x y := le_min hx.1 hy.1
  have hmα : min x y ≤ α := (min_le_left x y).trans hx.2
  have hprod_be : ∀ l1 l2 : ℝ, l1 ∈ Icc 0 L → l2 ∈ Icc 0 L →
      |e l2 * b l1 - e' l2 * b' l1| ≤ P_be := by
    intro l1 l2 hl1 hl2
    calc |e l2 * b l1 - e' l2 * b' l1|
        = |(b l1 - b' l1) * e l2 + b' l1 * (e l2 - e' l2)| := by ring_nf
      _ ≤ |(b l1 - b' l1) * e l2| + |b' l1 * (e l2 - e' l2)| := abs_add_le _ _
      _ = |b l1 - b' l1| * |e l2| + |b' l1| * |e l2 - e' l2| := by rw [abs_mul, abs_mul]
      _ ≤ eb * Me + Mb' * ee := by
          gcongr
          · exact hdb l1 hl1
          · exact hMe l2 hl2
          · exact hMb' l1 hl1
          · exact hde l2 hl2
  have hconv_bep : ∀ r q : ℝ, 0 ≤ r → r ≤ cMax → 0 ≤ q → r + q ≤ L →
      |conv1DR (shift1DR b r) (shift1DR ep r) q - conv1DR (shift1DR b' r) (shift1DR ep' r) q| ≤ C_bep := by
    intro r q hr _ hq hrq
    rw [conv1DR_shift_eq_Icc, conv1DR_shift_eq_Icc]
    exact abs_setIntegral_Icc_add_sub_sub_le hb hep hb' hep' hdb hdep hLep hLb' heb0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv_bpe : ∀ r q : ℝ, 0 ≤ r → r ≤ cMax → 0 ≤ q → r + q ≤ L →
      |conv1DR (shift1DR bp r) (shift1DR e r) q - conv1DR (shift1DR bp' r) (shift1DR e' r) q| ≤ C_bpe := by
    intro r q hr _ hq hrq
    rw [conv1DR_shift_eq_Icc, conv1DR_shift_eq_Icc]
    exact abs_setIntegral_Icc_add_sub_sub_le hbp he hbp' he' hdbp hde hLe hLbp' hebp0 hee0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv_bpep : ∀ r q : ℝ, 0 ≤ r → r ≤ cMax → 0 ≤ q → r + q ≤ L →
      |conv1DR (shift1DR bp r) (shift1DR ep r) q - conv1DR (shift1DR bp' r) (shift1DR ep' r) q| ≤ C_bpep := by
    intro r q hr _ hq hrq
    rw [conv1DR_shift_eq_Icc, conv1DR_shift_eq_Icc]
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dx_bpep : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DxR (shift1DR bp r) (sumArg2DR (shift1DR ep r)) q1 q2 -
        conv1DxR (shift1DR bp' r) (sumArg2DR (shift1DR ep' r)) q1 q2| ≤ C_bpep := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hq2, conv1DxR_shift_eq_Icc _ _ _ _ _ hq2]
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dx_epbp : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DxR (shift1DR ep r) (sumArg2DR (shift1DR bp r)) q1 q2 -
        conv1DxR (shift1DR ep' r) (sumArg2DR (shift1DR bp' r)) q1 q2| ≤ C_bpep := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hq2, conv1DxR_shift_eq_Icc _ _ _ _ _ hq2]
    have hswap : ∀ (f g : ℝ → ℝ),
        (∫ a in Icc (0 : ℝ) q1, f (r + a) * g (r + q1 + q2 - a)) =
          ∫ t in Icc (0 : ℝ) q1, g ((r + q2) + t) * f ((r + q1) - t) := by
      intro f g
      have h1 := setIntegral_Icc_reflect (a := 0) (b := q1) (s := q1)
        (fun t => g ((r + q2) + t) * f ((r + q1) - t))
      simp only [sub_self, sub_zero] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
      rw [mul_comm]; congr 2 <;> ring
    rw [hswap ep bp, hswap ep' bp']
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dy_bpep : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DyR (shift1DR bp r) (sumArg2DR (shift1DR ep r)) q1 q2 -
        conv1DyR (shift1DR bp' r) (sumArg2DR (shift1DR ep' r)) q1 q2| ≤ C_bpep := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DyR_shift_eq_Icc _ _ _ _ _ hq1, conv1DyR_shift_eq_Icc _ _ _ _ _ hq1]
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dy_epbp : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DyR (shift1DR ep r) (sumArg2DR (shift1DR bp r)) q1 q2 -
        conv1DyR (shift1DR ep' r) (sumArg2DR (shift1DR bp' r)) q1 q2| ≤ C_bpep := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DyR_shift_eq_Icc _ _ _ _ _ hq1, conv1DyR_shift_eq_Icc _ _ _ _ _ hq1]
    have hswap : ∀ (f g : ℝ → ℝ),
        (∫ a in Icc (0 : ℝ) q2, f (r + a) * g (r + q1 + q2 - a)) =
          ∫ t in Icc (0 : ℝ) q2, g ((r + q1) + t) * f ((r + q2) - t) := by
      intro f g
      have h1 := setIntegral_Icc_reflect (a := 0) (b := q2) (s := q2)
        (fun t => g ((r + q1) + t) * f ((r + q2) - t))
      simp only [sub_self, sub_zero] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
      rw [mul_comm]; congr 2 <;> ring
    rw [hswap ep bp, hswap ep' bp']
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dx_ebp : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DxR (shift1DR e r) (sumArg2DR (shift1DR bp r)) q1 q2 -
        conv1DxR (shift1DR e' r) (sumArg2DR (shift1DR bp' r)) q1 q2| ≤ C_bpe := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hq2, conv1DxR_shift_eq_Icc _ _ _ _ _ hq2]
    have hswap : ∀ (f g : ℝ → ℝ),
        (∫ a in Icc (0 : ℝ) q1, f (r + a) * g (r + q1 + q2 - a)) =
          ∫ t in Icc (0 : ℝ) q1, g ((r + q2) + t) * f ((r + q1) - t) := by
      intro f g
      have h1 := setIntegral_Icc_reflect (a := 0) (b := q1) (s := q1)
        (fun t => g ((r + q2) + t) * f ((r + q1) - t))
      simp only [sub_self, sub_zero] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
      rw [mul_comm]; congr 2 <;> ring
    rw [hswap e bp, hswap e' bp']
    exact abs_setIntegral_Icc_add_sub_sub_le hbp he hbp' he' hdbp hde hLe hLbp' hebp0 hee0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv1Dy_bep : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv1DyR (shift1DR b r) (sumArg2DR (shift1DR ep r)) q1 q2 -
        conv1DyR (shift1DR b' r) (sumArg2DR (shift1DR ep' r)) q1 q2| ≤ C_bep := by
    intro r q1 q2 hr hq1 hq2 hsum
    rw [conv1DyR_shift_eq_Icc _ _ _ _ _ hq1, conv1DyR_shift_eq_Icc _ _ _ _ _ hq1]
    exact abs_setIntegral_Icc_add_sub_sub_le hb hep hb' hep' hdb hdep hLep hLb' heb0 heep0
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hconv2D_bpep : ∀ r q1 q2 : ℝ, 0 ≤ r → 0 ≤ q1 → q1 ≤ α → 0 ≤ q2 → r + q1 + q2 ≤ L →
      |conv2DR (sumArg2DR (shift1DR bp r)) (sumArg2DR (shift1DR ep r)) q1 q2 -
        conv2DR (sumArg2DR (shift1DR bp' r)) (sumArg2DR (shift1DR ep' r)) q1 q2| ≤ α * C_bpep := by
    intro r q1 q2 hr hq1 hq1α hq2 hsum
    rw [conv2DR_shift_eq_Icc, conv2DR_shift_eq_Icc]
    have hcont1 : Continuous (fun a => ∫ b0 in Icc (0 : ℝ) q2, bp (r + a + b0) * ep (r + q1 + q2 - a - b0)) :=
      continuous_setIntegral_Icc ((hbp.comp (by fun_prop)).mul (hep.comp (by fun_prop)))
    have hcont2 : Continuous (fun a => ∫ b0 in Icc (0 : ℝ) q2, bp' (r + a + b0) * ep' (r + q1 + q2 - a - b0)) :=
      continuous_setIntegral_Icc ((hbp'.comp (by fun_prop)).mul (hep'.comp (by fun_prop)))
    refine (abs_setIntegral_Icc_sub_le_const hq1 hC_bpep0 hcont1.integrableOn_Icc hcont2.integrableOn_Icc ?_).trans
      (mul_le_mul_of_nonneg_right hq1α hC_bpep0)
    intro a ha
    have heq1 : (∫ b0 in Icc (0 : ℝ) q2, bp (r + a + b0) * ep (r + q1 + q2 - a - b0)) =
        ∫ b0 in Icc (0 : ℝ) q2, bp ((r + a) + b0) * ep ((r + q1 + q2 - a) - b0) := by rfl
    have heq2 : (∫ b0 in Icc (0 : ℝ) q2, bp' (r + a + b0) * ep' (r + q1 + q2 - a - b0)) =
        ∫ b0 in Icc (0 : ℝ) q2, bp' ((r + a) + b0) * ep' ((r + q1 + q2 - a) - b0) := by rfl
    rw [heq1, heq2]
    exact abs_setIntegral_Icc_add_sub_sub_le hbp hep hbp' hep' hdbp hdep hLep hLbp' hebp0 heep0
      (by linarith [ha.1]) (by linarith [ha.2]) (by linarith [ha.2]) (by linarith [ha.1])
  -- === LINE 1 ===
  have hL1 : |probe2Line1R b e ep x y - probe2Line1R b' e' ep' x y| ≤
      3 * C_be + (3 / 2 : ℝ) * α * C_bep := by
    unfold probe2Line1R
    -- Helper: conv1DxR v (probe1KernelR u) x y
    have h1x : |conv1DxR e (probe1KernelR b) x y - conv1DxR e' (probe1KernelR b') x y| ≤ (3 / 2 : ℝ) * C_be := by
      have heq : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          conv1DxR v (probe1KernelR u) x y =
            (1 / 2 : ℝ) * (∫ a in Icc (0 : ℝ) x, v (0 + a) * u |(x - y) - a|) +
            (1 / 2 : ℝ) * (∫ t in Icc (0 : ℝ) x, u (y + t) * v (x - t)) := by
        intro u v hu hv
        unfold conv1DxR probe1KernelR
        have hpt : (∫ a : ℝ, (if 0 ≤ a then v a else 0) *
            if 0 ≤ x - a ∧ 0 ≤ y then (1 / 2 : ℝ) * u |x - a - y| + (1 / 2 : ℝ) * u (x - a + y) else 0) =
            ∫ a in Icc (0 : ℝ) x, ((1 / 2 : ℝ) * (v (0 + a) * u |(x - y) - a|) +
              (1 / 2 : ℝ) * (v a * u (x + y - a))) := by
          rw [← integral_ite_Icc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
          by_cases ha : 0 ≤ a ∧ a ≤ x
          · have hxa : 0 ≤ x - a := by linarith [ha.2]
            simp only [ha.1, ha.2, hxa, hy.1, and_self, ↓reduceIte, zero_add]
            have h1 : x - a - y = (x - y) - a := by ring
            have h2 : x - a + y = x + y - a := by ring
            rw [h1, h2]; ring
          · by_cases h1 : 0 ≤ a
            · have h2 : ¬(a ≤ x) := fun h => ha ⟨h1, h⟩
              have hxa : ¬(0 ≤ x - a ∧ 0 ≤ y) := fun h => h2 (by linarith [h.1])
              simp only [h1, h2, hxa, and_false, ↓reduceIte, mul_zero]
            · simp only [h1, false_and, ↓reduceIte, zero_mul]
        have hi1 : IntegrableOn (fun a : ℝ => (1 / 2 : ℝ) * (v (0 + a) * u |(x - y) - a|)) (Icc (0 : ℝ) x) :=
          (continuous_const.mul ((hv.comp (continuous_const.add continuous_id)).mul (hu.comp (continuous_const.sub continuous_id).abs))).integrableOn_Icc
        have hi2 : IntegrableOn (fun a : ℝ => (1 / 2 : ℝ) * (v a * u (x + y - a))) (Icc (0 : ℝ) x) :=
          (continuous_const.mul (hv.mul (hu.comp (continuous_const.sub continuous_id)))).integrableOn_Icc
        rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        congr 2
        have href := setIntegral_Icc_reflect (a := 0) (b := x) (s := x) (fun t => u (y + t) * v (x - t))
        simp only [sub_self, sub_zero] at href
        rw [← href]
        refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
        rw [mul_comm]; congr 2 <;> ring
      rw [heq b e hb he, heq b' e' hb' he']
      have ha1 := abs_setIntegral_Icc_abs_sub_le hb he hb' he' hdb hde hLe hLb' heb0 hee0
        (q := x) (s := 0) (c := x - y) hx.1 le_rfl (by linarith [hx.2])
        (by linarith [hxy_diff.2]) (by
          have : (x - y) - x = -y := by ring
          rw [this, abs_neg, abs_of_nonneg hy.1]; linarith [hy.2])
      have ha2 := abs_setIntegral_Icc_add_sub_sub_le hb he hb' he' hdb hde hLe hLb' heb0 hee0
        (a := 0) (b := x) (s1 := y) (s2 := x)
        (by linarith [hy.1]) (by linarith [hx.2, hy.2]) (by linarith [hx.1]) (by linarith [hx.2])
      have hsp : ∀ a1 a2 d1 d2 : ℝ, ((1 / 2 : ℝ) * a1 + (1 / 2 : ℝ) * a2) - ((1 / 2 : ℝ) * d1 + (1 / 2 : ℝ) * d2) =
          (1 / 2 : ℝ) * (a1 - d1) + (1 / 2 : ℝ) * (a2 - d2) := fun _ _ _ _ => by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have h1y : |conv1DyR e (probe1KernelR b) x y - conv1DyR e' (probe1KernelR b') x y| ≤ (3 / 2 : ℝ) * C_be := by
      have heq : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          conv1DyR v (probe1KernelR u) x y =
            (1 / 2 : ℝ) * (∫ b0 in Icc (0 : ℝ) y, v (0 + b0) * u |(y - x) - b0|) +
            (1 / 2 : ℝ) * (∫ t in Icc (0 : ℝ) y, u (x + t) * v (y - t)) := by
        intro u v hu hv
        unfold conv1DyR probe1KernelR
        have hpt : (∫ b0 : ℝ, (if 0 ≤ b0 then v b0 else 0) *
            if 0 ≤ x ∧ 0 ≤ y - b0 then (1 / 2 : ℝ) * u |x - (y - b0)| + (1 / 2 : ℝ) * u (x + (y - b0)) else 0) =
            ∫ b0 in Icc (0 : ℝ) y, ((1 / 2 : ℝ) * (v (0 + b0) * u |(y - x) - b0|) +
              (1 / 2 : ℝ) * (v b0 * u (x + y - b0))) := by
          rw [← integral_ite_Icc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)
          by_cases hb0 : 0 ≤ b0 ∧ b0 ≤ y
          · have hyb : 0 ≤ y - b0 := by linarith [hb0.2]
            simp only [hb0.1, hb0.2, hyb, hx.1, and_self, ↓reduceIte, zero_add]
            have h1 : |x - (y - b0)| = |(y - x) - b0| := by rw [← abs_neg]; congr 1; ring
            have h2 : x + (y - b0) = x + y - b0 := by ring
            rw [h1, h2]; ring
          · by_cases h1 : 0 ≤ b0
            · have h2 : ¬(b0 ≤ y) := fun h => hb0 ⟨h1, h⟩
              have hyb : ¬(0 ≤ x ∧ 0 ≤ y - b0) := fun h => h2 (by linarith [h.2])
              simp only [h1, h2, hyb, and_false, ↓reduceIte, mul_zero]
            · simp only [h1, false_and, ↓reduceIte, zero_mul]
        have hi1 : IntegrableOn (fun b0 : ℝ => (1 / 2 : ℝ) * (v (0 + b0) * u |(y - x) - b0|)) (Icc (0 : ℝ) y) :=
          (continuous_const.mul ((hv.comp (continuous_const.add continuous_id)).mul (hu.comp (continuous_const.sub continuous_id).abs))).integrableOn_Icc
        have hi2 : IntegrableOn (fun b0 : ℝ => (1 / 2 : ℝ) * (v b0 * u (x + y - b0))) (Icc (0 : ℝ) y) :=
          (continuous_const.mul (hv.mul (hu.comp (continuous_const.sub continuous_id)))).integrableOn_Icc
        rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        congr 2
        have href := setIntegral_Icc_reflect (a := 0) (b := y) (s := y) (fun t => u (x + t) * v (y - t))
        simp only [sub_self, sub_zero] at href
        rw [← href]
        refine setIntegral_congr_fun measurableSet_Icc fun b0 _ => ?_
        rw [mul_comm]; congr 2 <;> ring
      rw [heq b e hb he, heq b' e' hb' he']
      have ha1 := abs_setIntegral_Icc_abs_sub_le hb he hb' he' hdb hde hLe hLb' heb0 hee0
        (q := y) (s := 0) (c := y - x) hy.1 le_rfl (by linarith [hy.2])
        (by rw [abs_sub_comm]; linarith [hxy_diff.2]) (by
          have : (y - x) - y = -x := by ring
          rw [this, abs_neg, abs_of_nonneg hx.1]; linarith [hx.2])
      have ha2 := abs_setIntegral_Icc_add_sub_sub_le hb he hb' he' hdb hde hLe hLb' heb0 hee0
        (a := 0) (b := y) (s1 := x) (s2 := y)
        (by linarith [hx.1]) (by linarith [hx.2, hy.2]) (by linarith [hy.1]) (by linarith [hy.2])
      have hsp : ∀ a1 a2 d1 d2 : ℝ, ((1 / 2 : ℝ) * a1 + (1 / 2 : ℝ) * a2) - ((1 / 2 : ℝ) * d1 + (1 / 2 : ℝ) * d2) =
          (1 / 2 : ℝ) * (a1 - d1) + (1 / 2 : ℝ) * (a2 - d2) := fun _ _ _ _ => by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have h12 : |conv2DR (sumArg2DR ep) (probe1KernelR b) x y -
        conv2DR (sumArg2DR ep') (probe1KernelR b') x y| ≤ (3 / 2 : ℝ) * α * C_bep := by
      have heq : ∀ (u vp : ℝ → ℝ),
          conv2DR (sumArg2DR vp) (probe1KernelR u) x y =
            ∫ a in Icc (0 : ℝ) x, ∫ b0 in Icc (0 : ℝ) y,
              vp (a + b0) * ((1 / 2 : ℝ) * u |(y - x + a) - b0| + (1 / 2 : ℝ) * u (x + y - a - b0)) := by
        intro u vp
        unfold conv2DR sumArg2DR probe1KernelR
        rw [← integral_ite_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        by_cases ha : 0 ≤ a ∧ a ≤ x
        · simp only [ha.1, ha.2, and_self, ↓reduceIte]
          rw [← integral_ite_Icc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)
          by_cases hb0 : 0 ≤ b0 ∧ b0 ≤ y
          · have hxa : 0 ≤ x - a := by linarith [ha.2]
            have hyb : 0 ≤ y - b0 := by linarith [hb0.2]
            simp only [hb0.1, hb0.2, hxa, hyb, and_self, ↓reduceIte]
            have h1 : |(x - a) - (y - b0)| = |(y - x + a) - b0| := by rw [← abs_neg]; congr 1; ring
            have h2 : x - a + (y - b0) = x + y - a - b0 := by ring
            rw [h1, h2]
          · by_cases hb1 : 0 ≤ b0
            · have hb2 : ¬(b0 ≤ y) := fun h => hb0 ⟨hb1, h⟩
              have hqb : ¬(0 ≤ x - a ∧ 0 ≤ y - b0) := fun h => hb2 (by linarith [h.2])
              simp only [hb1, hb2, hqb, and_false, ↓reduceIte, mul_zero]
            · simp only [hb1, and_false, false_and, ↓reduceIte, zero_mul]
        · simp only [ha, ↓reduceIte]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
          by_cases h1 : 0 ≤ a
          · have hqa : ¬(0 ≤ x - a ∧ 0 ≤ y - b0) := fun h => ha ⟨h1, by linarith [h.1]⟩
            simp only [hqa, ↓reduceIte, mul_zero]; rfl
          · have hab : ¬(0 ≤ a ∧ 0 ≤ b0) := fun h => h1 h.1
            simp only [hab, ↓reduceIte, zero_mul]; rfl
      rw [heq b ep, heq b' ep']
      have hcont : ∀ (u vp : ℝ → ℝ), Continuous u → Continuous vp →
          Continuous (fun a => ∫ b0 in Icc (0 : ℝ) y,
            vp (a + b0) * ((1 / 2 : ℝ) * u |(y - x + a) - b0| + (1 / 2 : ℝ) * u (x + y - a - b0))) := by
        intro u vp hu hvp
        exact continuous_setIntegral_Icc
          ((hvp.comp (by fun_prop)).mul
            ((continuous_const.mul (hu.comp (by fun_prop))).add (continuous_const.mul (hu.comp (by fun_prop)))))
      have houter := abs_setIntegral_Icc_sub_le_const hx.1 (by positivity : 0 ≤ (3 / 2 : ℝ) * C_bep)
        (hcont b ep hb hep).integrableOn_Icc (hcont b' ep' hb' hep').integrableOn_Icc ?_
      · calc _ ≤ x * ((3 / 2 : ℝ) * C_bep) := houter
          _ ≤ α * ((3 / 2 : ℝ) * C_bep) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
          _ = (3 / 2 : ℝ) * α * C_bep := by ring
      · intro a ha
        have hsp_in : ∀ (u vp : ℝ → ℝ), Continuous u → Continuous vp →
            (∫ b0 in Icc (0 : ℝ) y,
              vp (a + b0) * ((1 / 2 : ℝ) * u |(y - x + a) - b0| + (1 / 2 : ℝ) * u (x + y - a - b0))) =
            (1 / 2 : ℝ) * (∫ b0 in Icc (0 : ℝ) y, vp (a + b0) * u |(y - x + a) - b0|) +
            (1 / 2 : ℝ) * (∫ t in Icc (0 : ℝ) y, u ((x - a) + t) * vp ((a + y) - t)) := by
          intro u vp hu hvp
          have h1 : (∫ b0 in Icc (0 : ℝ) y,
              vp (a + b0) * ((1 / 2 : ℝ) * u |(y - x + a) - b0| + (1 / 2 : ℝ) * u (x + y - a - b0))) =
              ∫ b0 in Icc (0 : ℝ) y, ((1 / 2 : ℝ) * (vp (a + b0) * u |(y - x + a) - b0|) +
                (1 / 2 : ℝ) * (vp (a + b0) * u (x + y - a - b0))) := by
            refine setIntegral_congr_fun measurableSet_Icc fun b0 _ => by ring
          have hi1 : IntegrableOn (fun b0 : ℝ => (1 / 2 : ℝ) * (vp (a + b0) * u |(y - x + a) - b0|)) (Icc (0 : ℝ) y) :=
            (continuous_const.mul ((hvp.comp (continuous_const.add continuous_id)).mul (hu.comp (continuous_const.sub continuous_id).abs))).integrableOn_Icc
          have hi2 : IntegrableOn (fun b0 : ℝ => (1 / 2 : ℝ) * (vp (a + b0) * u (x + y - a - b0))) (Icc (0 : ℝ) y) :=
            (continuous_const.mul ((hvp.comp (continuous_const.add continuous_id)).mul (hu.comp (continuous_const.sub continuous_id)))).integrableOn_Icc
          rw [h1, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
          congr 2
          have href := setIntegral_Icc_reflect (a := 0) (b := y) (s := y)
            (fun t => u ((x - a) + t) * vp ((a + y) - t))
          simp only [sub_self, sub_zero] at href
          rw [← href]
          refine setIntegral_congr_fun measurableSet_Icc fun b0 _ => ?_
          rw [mul_comm]; congr 2 <;> ring
        rw [hsp_in b ep hb hep, hsp_in b' ep' hb' hep']
        have hc1 : |y - x + a| ≤ L := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, ha.1, ha.2]
        have hc2 : |(y - x + a) - y| ≤ L := by
          have : (y - x + a) - y = a - x := by ring
          rw [this, abs_le]; constructor <;> linarith [hx.1, hx.2, ha.1, ha.2]
        have hb1 := abs_setIntegral_Icc_abs_sub_le hb hep hb' hep' hdb hdep hLep hLb' heb0 heep0
          (q := y) (s := a) (c := y - x + a) hy.1 ha.1 (by linarith [ha.2, hy.2, hx.2]) hc1 hc2
        have hb2 := abs_setIntegral_Icc_add_sub_sub_le hb hep hb' hep' hdb hdep hLep hLb' heb0 heep0
          (a := 0) (b := y) (s1 := x - a) (s2 := a + y)
          (by linarith [ha.2]) (by linarith [hx.2, hy.2, ha.1]) (by linarith [ha.1]) (by linarith [ha.2, hx.2, hy.2])
        have hsp : ∀ a1 a2 d1 d2 : ℝ, ((1 / 2 : ℝ) * a1 + (1 / 2 : ℝ) * a2) - ((1 / 2 : ℝ) * d1 + (1 / 2 : ℝ) * d2) =
            (1 / 2 : ℝ) * (a1 - d1) + (1 / 2 : ℝ) * (a2 - d2) := fun _ _ _ _ => by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    have hsp : ∀ a1 a2 a3 d1 d2 d3 : ℝ, (a1 + a2 + a3) - (d1 + d2 + d3) =
        (a1 - d1) + (a2 - d2) + (a3 - d3) := fun _ _ _ _ _ _ => by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  -- === LINE 2 ===
  have hL2 : |probe2Line2R_trunc cMax bp ep x y - probe2Line2R_trunc cMax bp' ep' x y| ≤
      (1 / 4 : ℝ) * cMax * α * C_bpep + (1 / 2 : ℝ) * α ^ 2 * C_bpep := by
    unfold probe2Line2R_trunc
    have hmc_gen : ∀ z q : ℝ, 0 ≤ z → z ≤ α → 0 ≤ q → cMax + q ≤ L →
        |corrMinConv1DR cMax bp ep z q - corrMinConv1DR cMax bp' ep' z q| ≤ cMax * α * C_bpep := by
      intro z q hz0 hzα hq0 hcq
      unfold corrMinConv1DR
      have hi : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          IntegrableOn (fun r => min r z * conv1DR (shift1DR u r) (shift1DR v r) q) (Ioc (0 : ℝ) cMax) := by
        intro u v hu hv
        have hc : Continuous (fun r => conv1DR (shift1DR u r) (shift1DR v r) q) := by
          simp_rw [conv1DR_shift_eq_Icc]
          exact continuous_setIntegral_Icc
            ((hu.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
              (hv.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + q - p.2)))
        exact ((continuous_id.min continuous_const).mul hc).integrableOn_Ioc
      have hbd := abs_setIntegral_Ioc_sub_le_const hcMax (mul_nonneg hα hC_bpep0)
        (hi bp ep hbp hep) (hi bp' ep' hbp' hep') (fun r hr => by
          rw [← mul_sub, abs_mul]
          have hmin0 : 0 ≤ min r z := le_min hr.1.le hz0
          have hminα : min r z ≤ α := (min_le_right r z).trans hzα
          rw [abs_of_nonneg hmin0]
          exact mul_le_mul hminα (hconv_bpep r q hr.1.le hr.2 hq0 (by linarith [hr.2]))
            (abs_nonneg _) hα)
      linarith
    have hbranch : |((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp ep y (x - y) else 0) +
          (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp ep x (y - x) else 0)) -
        ((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp' ep' y (x - y) else 0) +
          (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp' ep' x (y - x) else 0))| ≤ cMax * α * C_bpep := by
      rcases le_or_gt y x with hyx | hxy
      · have h1 : 0 ≤ y ∧ 0 ≤ x - y := ⟨hy.1, by linarith⟩
        have h2 : ¬(0 ≤ x ∧ 0 < y - x) := fun h => by linarith [h.2]
        simp only [h1.1, h1.2, h2, and_self, ↓reduceIte, add_zero]
        exact hmc_gen y (x - y) hy.1 hy.2 (by linarith) (by linarith [hx.2, hy.1])
      · have h1 : ¬(0 ≤ y ∧ 0 ≤ x - y) := fun h => by linarith [h.2]
        have h2 : 0 ≤ x ∧ 0 < y - x := ⟨hx.1, by linarith⟩
        simp only [h1, h2.1, h2.2, and_self, ↓reduceIte, zero_add]
        exact hmc_gen x (y - x) hx.1 hx.2 (by linarith) (by linarith [hy.2, hx.1])
    have hms_pt : ∀ z ∈ Icc (0 : ℝ) (min x y),
        |corrMinSymTensorR cMax bp ep z (x - z) (y - z) -
          corrMinSymTensorR cMax bp' ep' z (x - z) (y - z)| ≤ 2 * α * C_bpep := by
      intro z hz
      unfold corrMinSymTensorR
      have hxz : 0 ≤ x - z := by linarith [hz.2, min_le_left x y]
      have hyz : 0 ≤ y - z := by linarith [hz.2, min_le_right x y]
      have hzα : z ≤ α := hz.2.trans hmα
      have hi : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          IntegrableOn (fun r => min r z * (u (r + (x - z)) * v (r + (y - z)) + v (r + (x - z)) * u (r + (y - z))))
            (Ioc (0 : ℝ) cMax) := by
        intro u v hu hv
        exact ((continuous_id.min continuous_const).mul
          (((hu.comp (by fun_prop)).mul (hv.comp (by fun_prop))).add
            ((hv.comp (by fun_prop)).mul (hu.comp (by fun_prop))))).integrableOn_Ioc
      have hdom : IntegrableOn (fun r => α * (ebp * |ep ((y - z) + r)| + |bp' ((x - z) + r)| * eep +
          (ebp * |ep ((x - z) + r)| + |bp' ((y - z) + r)| * eep))) (Ioc (0 : ℝ) cMax) :=
        (continuous_const.mul
          (((continuous_const.mul (hep.comp (by fun_prop)).abs).add
            ((hbp'.comp (by fun_prop)).abs.mul continuous_const)).add
           ((continuous_const.mul (hep.comp (by fun_prop)).abs).add
            ((hbp'.comp (by fun_prop)).abs.mul continuous_const)))).integrableOn_Ioc
      rw [← integral_sub (hi bp ep hbp hep) (hi bp' ep' hbp' hep')]
      calc |∫ r in Ioc (0 : ℝ) cMax, (min r z * (bp (r + (x - z)) * ep (r + (y - z)) + ep (r + (x - z)) * bp (r + (y - z))) -
            min r z * (bp' (r + (x - z)) * ep' (r + (y - z)) + ep' (r + (x - z)) * bp' (r + (y - z))))|
          ≤ ∫ r in Ioc (0 : ℝ) cMax, |min r z * (bp (r + (x - z)) * ep (r + (y - z)) + ep (r + (x - z)) * bp (r + (y - z))) -
            min r z * (bp' (r + (x - z)) * ep' (r + (y - z)) + ep' (r + (x - z)) * bp' (r + (y - z)))| :=
            abs_integral_le_integral_abs _
        _ ≤ ∫ r in Ioc (0 : ℝ) cMax, α * (ebp * |ep ((y - z) + r)| + |bp' ((x - z) + r)| * eep +
            (ebp * |ep ((x - z) + r)| + |bp' ((y - z) + r)| * eep)) := by
            refine setIntegral_mono_on ((hi bp ep hbp hep).sub (hi bp' ep' hbp' hep')).abs hdom measurableSet_Ioc fun r hr => ?_
            have hr0 : 0 ≤ r := hr.1.le
            have hmin0 : 0 ≤ min r z := le_min hr0 hz.1
            have hminα : min r z ≤ α := (min_le_right r z).trans hzα
            have h1in : r + (x - z) ∈ Icc 0 L := ⟨by linarith, by linarith [hr.2, hx.2, hz.1]⟩
            have h2in : r + (y - z) ∈ Icc 0 L := ⟨by linarith, by linarith [hr.2, hy.2, hz.1]⟩
            rw [← mul_sub, abs_mul, abs_of_nonneg hmin0]
            have hterm : |(bp (r + (x - z)) * ep (r + (y - z)) + ep (r + (x - z)) * bp (r + (y - z))) -
                (bp' (r + (x - z)) * ep' (r + (y - z)) + ep' (r + (x - z)) * bp' (r + (y - z)))| ≤
                ebp * |ep ((y - z) + r)| + |bp' ((x - z) + r)| * eep +
                (ebp * |ep ((x - z) + r)| + |bp' ((y - z) + r)| * eep) := by
              have hsplit : (bp (r + (x - z)) * ep (r + (y - z)) + ep (r + (x - z)) * bp (r + (y - z))) -
                  (bp' (r + (x - z)) * ep' (r + (y - z)) + ep' (r + (x - z)) * bp' (r + (y - z))) =
                  ((bp (r + (x - z)) - bp' (r + (x - z))) * ep (r + (y - z)) + bp' (r + (x - z)) * (ep (r + (y - z)) - ep' (r + (y - z)))) +
                  ((bp (r + (y - z)) - bp' (r + (y - z))) * ep (r + (x - z)) + bp' (r + (y - z)) * (ep (r + (x - z)) - ep' (r + (x - z)))) := by ring
              rw [hsplit]
              have htri1 := abs_add_le
                ((bp (r + (x - z)) - bp' (r + (x - z))) * ep (r + (y - z)) + bp' (r + (x - z)) * (ep (r + (y - z)) - ep' (r + (y - z))))
                ((bp (r + (y - z)) - bp' (r + (y - z))) * ep (r + (x - z)) + bp' (r + (y - z)) * (ep (r + (x - z)) - ep' (r + (x - z))))
              have htri2 := abs_add_le ((bp (r + (x - z)) - bp' (r + (x - z))) * ep (r + (y - z))) (bp' (r + (x - z)) * (ep (r + (y - z)) - ep' (r + (y - z))))
              have htri3 := abs_add_le ((bp (r + (y - z)) - bp' (r + (y - z))) * ep (r + (x - z))) (bp' (r + (y - z)) * (ep (r + (x - z)) - ep' (r + (x - z))))
              simp only [abs_mul] at htri2 htri3
              have hb1 := hdbp _ h1in
              have hb2 := hdbp _ h2in
              have he1 := hdep _ h1in
              have he2 := hdep _ h2in
              have ha1 : r + (x - z) = (x - z) + r := by ring
              have ha2 : r + (y - z) = (y - z) + r := by ring
              rw [ha1] at hb1 he1; rw [ha2] at hb2 he2; rw [ha1, ha2] at htri1 htri2 htri3 ⊢
              have g1 : |bp ((x - z) + r) - bp' ((x - z) + r)| * |ep ((y - z) + r)| ≤ ebp * |ep ((y - z) + r)| :=
                mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
              have g2 : |bp' ((x - z) + r)| * |ep ((y - z) + r) - ep' ((y - z) + r)| ≤ |bp' ((x - z) + r)| * eep :=
                mul_le_mul_of_nonneg_left he2 (abs_nonneg _)
              have g3 : |bp ((y - z) + r) - bp' ((y - z) + r)| * |ep ((x - z) + r)| ≤ ebp * |ep ((x - z) + r)| :=
                mul_le_mul_of_nonneg_right hb2 (abs_nonneg _)
              have g4 : |bp' ((y - z) + r)| * |ep ((x - z) + r) - ep' ((x - z) + r)| ≤ |bp' ((y - z) + r)| * eep :=
                mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
              linarith
            exact mul_le_mul hminα hterm (abs_nonneg _) hα
        _ = α * (ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((y - z) + r)|) +
              (∫ r in Icc (0 : ℝ) cMax, |bp' ((x - z) + r)|) * eep +
              (ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((x - z) + r)|) +
              (∫ r in Icc (0 : ℝ) cMax, |bp' ((y - z) + r)|) * eep)) := by
            rw [setIntegral_Ioc_eq_Icc, integral_const_mul]
            have j1 : IntegrableOn (fun r => ebp * |ep ((y - z) + r)|) (Icc (0 : ℝ) cMax) :=
              (continuous_const.mul (hep.comp (by fun_prop)).abs).integrableOn_Icc
            have j2 : IntegrableOn (fun r => |bp' ((x - z) + r)| * eep) (Icc (0 : ℝ) cMax) :=
              ((hbp'.comp (by fun_prop)).abs.mul continuous_const).integrableOn_Icc
            have j3 : IntegrableOn (fun r => ebp * |ep ((x - z) + r)|) (Icc (0 : ℝ) cMax) :=
              (continuous_const.mul (hep.comp (by fun_prop)).abs).integrableOn_Icc
            have j4 : IntegrableOn (fun r => |bp' ((y - z) + r)| * eep) (Icc (0 : ℝ) cMax) :=
              ((hbp'.comp (by fun_prop)).abs.mul continuous_const).integrableOn_Icc
            have j12 : IntegrableOn (fun r => ebp * |ep ((y - z) + r)| + |bp' ((x - z) + r)| * eep) (Icc (0 : ℝ) cMax) := j1.add j2
            have j34 : IntegrableOn (fun r => ebp * |ep ((x - z) + r)| + |bp' ((y - z) + r)| * eep) (Icc (0 : ℝ) cMax) := j3.add j4
            rw [integral_add j12 j34, integral_add j1 j2, integral_add j3 j4,
              integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const]
        _ ≤ 2 * α * C_bpep := by
            have s1 := (setIntegral_abs_shift_le hep (a := 0) (b := cMax) (s := y - z) (by linarith) (by linarith [hy.2, hz.1])).trans hLep
            have s2 := (setIntegral_abs_shift_le hbp' (a := 0) (b := cMax) (s := x - z) (by linarith) (by linarith [hx.2, hz.1])).trans hLbp'
            have s3 := (setIntegral_abs_shift_le hep (a := 0) (b := cMax) (s := x - z) (by linarith) (by linarith [hx.2, hz.1])).trans hLep
            have s4 := (setIntegral_abs_shift_le hbp' (a := 0) (b := cMax) (s := y - z) (by linarith) (by linarith [hy.2, hz.1])).trans hLbp'
            have g1 : ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((y - z) + r)|) ≤ ebp * Lep := mul_le_mul_of_nonneg_left s1 hebp0
            have g2 : (∫ r in Icc (0 : ℝ) cMax, |bp' ((x - z) + r)|) * eep ≤ Lbp' * eep := mul_le_mul_of_nonneg_right s2 heep0
            have g3 : ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((x - z) + r)|) ≤ ebp * Lep := mul_le_mul_of_nonneg_left s3 hebp0
            have g4 : (∫ r in Icc (0 : ℝ) cMax, |bp' ((y - z) + r)|) * eep ≤ Lbp' * eep := mul_le_mul_of_nonneg_right s4 heep0
            have hsum : ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((y - z) + r)|) +
                (∫ r in Icc (0 : ℝ) cMax, |bp' ((x - z) + r)|) * eep +
                (ebp * (∫ r in Icc (0 : ℝ) cMax, |ep ((x - z) + r)|) +
                (∫ r in Icc (0 : ℝ) cMax, |bp' ((y - z) + r)|) * eep) ≤ 2 * C_bpep := by
              dsimp only [C_bpep]; linarith
            calc α * _ ≤ α * (2 * C_bpep) := mul_le_mul_of_nonneg_left hsum hα
              _ = 2 * α * C_bpep := by ring
    have hms_int : |(∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensorR cMax bp ep z (x - z) (y - z) else 0) -
        (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrMinSymTensorR cMax bp' ep' z (x - z) (y - z) else 0)| ≤ 2 * α ^ 2 * C_bpep := by
      have hrew : ∀ (f : ℝ → ℝ), (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then f z else 0) =
          ∫ z in Icc (0 : ℝ) (min x y), f z := by
        intro f
        rw [← integral_ite_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        have hiff : (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) ↔ (0 ≤ z ∧ z ≤ min x y) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, le_min (by linarith) (by linarith)⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [le_min_iff.mp h2 |>.1], by linarith [le_min_iff.mp h2 |>.2]⟩
        simp only [hiff]
      rw [hrew, hrew]
      have hcont : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          Continuous (fun z => corrMinSymTensorR cMax u v z (x - z) (y - z)) := by
        intro u v hu hv
        unfold corrMinSymTensorR
        have hIoc : ∀ z, (∫ r in Ioc (0 : ℝ) cMax, min r z * (u (r + (x - z)) * v (r + (y - z)) + v (r + (x - z)) * u (r + (y - z)))) =
            ∫ r in Icc (0 : ℝ) cMax, min r z * (u (r + (x - z)) * v (r + (y - z)) + v (r + (x - z)) * u (r + (y - z))) :=
          fun z => setIntegral_Ioc_eq_Icc _
        simp_rw [hIoc]
        exact continuous_setIntegral_Icc
          ((continuous_snd.min continuous_fst).mul
            (((hu.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + (x - p.1))).mul
              (hv.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + (y - p.1)))).add
             ((hv.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + (x - p.1))).mul
              (hu.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + (y - p.1))))))
      have hbd := (abs_setIntegral_Icc_sub_le_const hm0 (by positivity)
        (hcont bp ep hbp hep).integrableOn_Icc (hcont bp' ep' hbp' hep').integrableOn_Icc hms_pt).trans
        (mul_le_mul_of_nonneg_right hmα (by positivity))
      linarith
    have hsp : ∀ a1 a2 d1 d2 : ℝ, (-(1 / 4 : ℝ) * (a1 - a2)) - (-(1 / 4 : ℝ) * (d1 - d2)) =
        -(1 / 4 : ℝ) * ((a1 - d1) - (a2 - d2)) := fun _ _ _ _ => by ring
    rw [hsp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri := abs_sub
      (((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp ep y (x - y) else 0) +
        (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp ep x (y - x) else 0)) -
       ((if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp' ep' y (x - y) else 0) +
        (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp' ep' x (y - x) else 0)))
      ((∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrMinSymTensorR cMax bp ep z (x - z) (y - z) else 0) -
       (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrMinSymTensorR cMax bp' ep' z (x - z) (y - z) else 0))
    linarith
  -- === LINE 3 ===
  have hL3 : |probe2Line3R_trunc cMax b bp e ep x y - probe2Line3R_trunc cMax b' bp' e' ep' x y| ≤
      (1 / 2 : ℝ) * (cMax + α) * (C_bpe + C_bep) + α * cMax * C_bpep := by
    unfold probe2Line3R_trunc
    have htc_bpe : ∀ z q : ℝ, 0 ≤ q → cMax + q ≤ L →
        |corrTailConv1DR cMax bp e z q - corrTailConv1DR cMax bp' e' z q| ≤ cMax * C_bpe := by
      intro z q hq hcq
      unfold corrTailConv1DR
      have hi : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          IntegrableOn (fun r => if z < r then conv1DR (shift1DR u r) (shift1DR v r) q else 0)
            (Ioc (0 : ℝ) cMax) := by
        intro u v hu hv
        have hc : Continuous (fun r => conv1DR (shift1DR u r) (shift1DR v r) q) := by
          simp_rw [conv1DR_shift_eq_Icc]
          exact continuous_setIntegral_Icc ((hu.comp (by fun_prop)).mul (hv.comp (by fun_prop)))
        exact (hc.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
          (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
      refine abs_setIntegral_Ioc_sub_le_const hcMax hC_bpe0 (hi bp e hbp he) (hi bp' e' hbp' he') ?_
      intro r hr
      by_cases hzr : z < r
      · simp only [hzr, ↓reduceIte]
        exact hconv_bpe r q hr.1.le hr.2 hq (by linarith [hr.2])
      · simp [hzr, hC_bpe0]
    have htc_bep : ∀ z q : ℝ, 0 ≤ q → cMax + q ≤ L →
        |corrTailConv1DR cMax b ep z q - corrTailConv1DR cMax b' ep' z q| ≤ cMax * C_bep := by
      intro z q hq hcq
      unfold corrTailConv1DR
      have hi : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          IntegrableOn (fun r => if z < r then conv1DR (shift1DR u r) (shift1DR v r) q else 0)
            (Ioc (0 : ℝ) cMax) := by
        intro u v hu hv
        have hc : Continuous (fun r => conv1DR (shift1DR u r) (shift1DR v r) q) := by
          simp_rw [conv1DR_shift_eq_Icc]
          exact continuous_setIntegral_Icc ((hu.comp (by fun_prop)).mul (hv.comp (by fun_prop)))
        exact (hc.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
          (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
      refine abs_setIntegral_Ioc_sub_le_const hcMax hC_bep0 (hi b ep hb hep) (hi b' ep' hb' hep') ?_
      intro r hr
      by_cases hzr : z < r
      · simp only [hzr, ↓reduceIte]
        exact hconv_bep r q hr.1.le hr.2 hq (by linarith [hr.2])
      · simp [hzr, hC_bep0]
    have hth_pt : ∀ z ∈ Icc (0 : ℝ) (min x y),
        |corrTailH2dR cMax b bp e ep z (x - z) (y - z) -
          corrTailH2dR cMax b' bp' e' ep' z (x - z) (y - z)| ≤
          (1 / 2 : ℝ) * (C_bpe + C_bep) + cMax * C_bpep := by
      intro z hz
      have hxz : 0 ≤ x - z := by linarith [hz.2, min_le_left x y]
      have hyz : 0 ≤ y - z := by linarith [hz.2, min_le_right x y]
      unfold corrTailH2dR
      have hsplit_H : ∀ (u up v vp : ℝ → ℝ), Continuous u → Continuous up → Continuous v → Continuous vp →
          (∫ r in Ioc (0 : ℝ) cMax,
            if z < r then probe2H2dR (shift1DR u r) (shift1DR up r) (shift1DR v r) (shift1DR vp r) (x - z) (y - z) else 0) =
          -(1 / 2 : ℝ) * (∫ r in Icc (min z cMax) cMax, up ((y - z) + r) * v ((x - z) + r)) -
          (1 / 2 : ℝ) * (∫ r in Icc (min z cMax) cMax, u ((y - z) + r) * vp ((x - z) + r)) +
          (∫ r in Ioc (0 : ℝ) cMax, if z < r then
            (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
              conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
            (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
              conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z)) else 0) := by
        intro u up v vp hu hup hv hvp
        have hcont_c : Continuous (fun r =>
            (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
              conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
            (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
              conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z))) := by
          simp_rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hyz, conv1DyR_shift_eq_Icc _ _ _ _ _ hxz]
          have c1 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - z), up (r + a) * vp (r + (x - z) + (y - z) - a)) :=
            continuous_setIntegral_Icc ((hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
              (hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
          have c2 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - z), vp (r + a) * up (r + (x - z) + (y - z) - a)) :=
            continuous_setIntegral_Icc ((hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
              (hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
          have c3 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (y - z), vp (r + a) * up (r + (x - z) + (y - z) - a)) :=
            continuous_setIntegral_Icc ((hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
              (hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
          have c4 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (y - z), up (r + a) * vp (r + (x - z) + (y - z) - a)) :=
            continuous_setIntegral_Icc ((hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
              (hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
          fun_prop
        have hc_p1 : Continuous (fun r => -(1 / 2 : ℝ) * (up ((y - z) + r) * v ((x - z) + r))) :=
          continuous_const.mul ((hup.comp (continuous_const.add continuous_id)).mul (hv.comp (continuous_const.add continuous_id)))
        have hi_p1 : IntegrableOn (fun r => if z < r then -(1 / 2 : ℝ) * (up ((y - z) + r) * v ((x - z) + r)) else 0)
            (Ioc (0 : ℝ) cMax) :=
          (hc_p1.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
            (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
        have hc_p2 : Continuous (fun r => -(1 / 2 : ℝ) * (u ((y - z) + r) * vp ((x - z) + r))) :=
          continuous_const.mul ((hu.comp (continuous_const.add continuous_id)).mul (hvp.comp (continuous_const.add continuous_id)))
        have hi_p2 : IntegrableOn (fun r => if z < r then -(1 / 2 : ℝ) * (u ((y - z) + r) * vp ((x - z) + r)) else 0)
            (Ioc (0 : ℝ) cMax) :=
          (hc_p2.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
            (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
        have hi_c : IntegrableOn (fun r => if z < r then
            (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
              conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
            (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
              conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z)) else 0) (Ioc (0 : ℝ) cMax) :=
          (hcont_c.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
            (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
        have hpoint : ∀ r ∈ Ioc (0 : ℝ) cMax,
            (if z < r then probe2H2dR (shift1DR u r) (shift1DR up r) (shift1DR v r) (shift1DR vp r) (x - z) (y - z) else 0) =
            (if z < r then -(1 / 2 : ℝ) * (up ((y - z) + r) * v ((x - z) + r)) else 0) +
            (if z < r then -(1 / 2 : ℝ) * (u ((y - z) + r) * vp ((x - z) + r)) else 0) +
            (if z < r then
              (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
                conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
              (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
                conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z)) else 0) := by
          intro r _
          by_cases hzr : z < r
          · simp only [hzr, ↓reduceIte]; unfold probe2H2dR
            have hs1 : shift1DR v r (x - z) * shift1DR up r (y - z) = up ((y - z) + r) * v ((x - z) + r) := by
              unfold shift1DR; rw [mul_comm, add_comm r (y - z), add_comm r (x - z)]
            have hs2 : shift1DR vp r (x - z) * shift1DR u r (y - z) = u ((y - z) + r) * vp ((x - z) + r) := by
              unfold shift1DR; rw [mul_comm, add_comm r (y - z), add_comm r (x - z)]
            rw [hs1, hs2]; ring
          · simp [hzr]
        have hi_12 : IntegrableOn (fun r =>
            (if z < r then -(1 / 2 : ℝ) * (up ((y - z) + r) * v ((x - z) + r)) else 0) +
            (if z < r then -(1 / 2 : ℝ) * (u ((y - z) + r) * vp ((x - z) + r)) else 0)) (Ioc (0 : ℝ) cMax) :=
          hi_p1.add hi_p2
        rw [setIntegral_congr_fun measurableSet_Ioc hpoint,
          integral_add hi_12 hi_c, integral_add hi_p1 hi_p2]
        have htail_Icc : ∀ (g : ℝ → ℝ),
            (∫ r in Ioc (0 : ℝ) cMax, if z < r then -(1 / 2 : ℝ) * g r else 0) =
            -(1 / 2 : ℝ) * (∫ r in Icc (min z cMax) cMax, g r) := by
          intro g
          rw [← setIntegral_Ioc_eq_Icc, ← integral_const_mul]
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
          by_cases hrc : r ≤ cMax
          · by_cases hzr : z < r
            · have hr0 : 0 < r := lt_of_le_of_lt hz.1 hzr
              have hm : min z cMax < r := lt_of_le_of_lt (min_le_left z cMax) hzr
              simp [Set.indicator, Set.mem_Ioc, hr0, hrc, hzr, hm]
            · have hnot : ¬(min z cMax < r) := by
                intro h
                rcases min_cases z cMax with ⟨h1, _⟩ | ⟨h1, _⟩
                · rw [h1] at h; exact hzr h
                · rw [h1] at h; linarith
              simp [Set.indicator, Set.mem_Ioc, hrc, hzr, hnot]
          · simp [Set.indicator, Set.mem_Ioc, hrc]
        rw [htail_Icc, htail_Icc]; ring
      rw [hsplit_H b bp e ep hb hbp he hep, hsplit_H b' bp' e' ep' hb' hbp' he' hep']
      have hp1 := abs_setIntegral_Icc_add_add_sub_le hbp he hbp' he' hdbp hde hLe hLbp' hebp0 hee0
        (a := min z cMax) (b := cMax) (s1 := y - z) (s2 := x - z)
        (by linarith [le_min hz.1 hcMax]) (by linarith [hy.2, hz.1])
        (by linarith [le_min hz.1 hcMax]) (by linarith [hx.2, hz.1])
      have hp2 := abs_setIntegral_Icc_add_add_sub_le hb hep hb' hep' hdb hdep hLep hLb' heb0 heep0
        (a := min z cMax) (b := cMax) (s1 := y - z) (s2 := x - z)
        (by linarith [le_min hz.1 hcMax]) (by linarith [hy.2, hz.1])
        (by linarith [le_min hz.1 hcMax]) (by linarith [hx.2, hz.1])
      have hc_int : |(∫ r in Ioc (0 : ℝ) cMax, if z < r then
            (1 / 4 : ℝ) * (conv1DxR (shift1DR bp r) (sumArg2DR (shift1DR ep r)) (x - z) (y - z) -
              conv1DxR (shift1DR ep r) (sumArg2DR (shift1DR bp r)) (x - z) (y - z)) +
            (1 / 4 : ℝ) * (conv1DyR (shift1DR ep r) (sumArg2DR (shift1DR bp r)) (x - z) (y - z) -
              conv1DyR (shift1DR bp r) (sumArg2DR (shift1DR ep r)) (x - z) (y - z)) else 0) -
          (∫ r in Ioc (0 : ℝ) cMax, if z < r then
            (1 / 4 : ℝ) * (conv1DxR (shift1DR bp' r) (sumArg2DR (shift1DR ep' r)) (x - z) (y - z) -
              conv1DxR (shift1DR ep' r) (sumArg2DR (shift1DR bp' r)) (x - z) (y - z)) +
            (1 / 4 : ℝ) * (conv1DyR (shift1DR ep' r) (sumArg2DR (shift1DR bp' r)) (x - z) (y - z) -
              conv1DyR (shift1DR bp' r) (sumArg2DR (shift1DR ep' r)) (x - z) (y - z)) else 0)| ≤ cMax * C_bpep := by
        have hi : ∀ (up vp : ℝ → ℝ), Continuous up → Continuous vp →
            IntegrableOn (fun r => if z < r then
              (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
                conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
              (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
                conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z)) else 0)
              (Ioc (0 : ℝ) cMax) := by
          intro up vp hup hvp
          have hcont : Continuous (fun r =>
              (1 / 4 : ℝ) * (conv1DxR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z) -
                conv1DxR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z)) +
              (1 / 4 : ℝ) * (conv1DyR (shift1DR vp r) (sumArg2DR (shift1DR up r)) (x - z) (y - z) -
                conv1DyR (shift1DR up r) (sumArg2DR (shift1DR vp r)) (x - z) (y - z))) := by
            simp_rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hyz, conv1DyR_shift_eq_Icc _ _ _ _ _ hxz]
            have c1 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - z), up (r + a) * vp (r + (x - z) + (y - z) - a)) :=
              continuous_setIntegral_Icc ((hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
            have c2 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - z), vp (r + a) * up (r + (x - z) + (y - z) - a)) :=
              continuous_setIntegral_Icc ((hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
            have c3 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (y - z), vp (r + a) * up (r + (x - z) + (y - z) - a)) :=
              continuous_setIntegral_Icc ((hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
            have c4 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (y - z), up (r + a) * vp (r + (x - z) + (y - z) - a)) :=
              continuous_setIntegral_Icc ((hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + (x - z) + (y - z) - p.2)))
            fun_prop
          exact (hcont.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
            (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
        refine abs_setIntegral_Ioc_sub_le_const hcMax hC_bpep0 (hi bp ep hbp hep) (hi bp' ep' hbp' hep') ?_
        intro r hr
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          have hsum : r + (x - z) + (y - z) ≤ L := by linarith [hr.2, hx.2, hy.2, hz.1]
          have b1 := hconv1Dx_bpep r (x - z) (y - z) hr.1.le hxz hyz hsum
          have b2 := hconv1Dx_epbp r (x - z) (y - z) hr.1.le hxz hyz hsum
          have b3 := hconv1Dy_epbp r (x - z) (y - z) hr.1.le hxz hyz hsum
          have b4 := hconv1Dy_bpep r (x - z) (y - z) hr.1.le hxz hyz hsum
          have hsp : ∀ a1 a2 a3 a4 d1 d2 d3 d4 : ℝ,
              ((1 / 4 : ℝ) * (a1 - a2) + (1 / 4 : ℝ) * (a3 - a4)) -
              ((1 / 4 : ℝ) * (d1 - d2) + (1 / 4 : ℝ) * (d3 - d4)) =
              (1 / 4 : ℝ) * (a1 - d1) - (1 / 4 : ℝ) * (a2 - d2) +
              (1 / 4 : ℝ) * (a3 - d3) - (1 / 4 : ℝ) * (a4 - d4) := fun _ _ _ _ _ _ _ _ => by ring
          rw [hsp]
          refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ((add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_))
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith
        · simp [hzr, hC_bpep0]
      have hsp : ∀ a1 a2 a3 d1 d2 d3 : ℝ,
          (-(1 / 2 : ℝ) * a1 - (1 / 2 : ℝ) * a2 + a3) - (-(1 / 2 : ℝ) * d1 - (1 / 2 : ℝ) * d2 + d3) =
          -(1 / 2 : ℝ) * (a1 - d1) - (1 / 2 : ℝ) * (a2 - d2) + (a3 - d3) := fun _ _ _ _ _ _ => by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hth_int : |(∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0) -
        (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          corrTailH2dR cMax b' bp' e' ep' z (x - z) (y - z) else 0)| ≤
        α * ((1 / 2 : ℝ) * (C_bpe + C_bep) + cMax * C_bpep) := by
      have hrew : ∀ (f : ℝ → ℝ), (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then f z else 0) =
          ∫ z in Icc (0 : ℝ) (min x y), f z := by
        intro f
        rw [← integral_ite_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        have hiff : (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) ↔ (0 ≤ z ∧ z ≤ min x y) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, le_min (by linarith) (by linarith)⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [le_min_iff.mp h2 |>.1], by linarith [le_min_iff.mp h2 |>.2]⟩
        simp only [hiff]
      rw [hrew, hrew]
      have hcont_H : ∀ (u up v vp : ℝ → ℝ), Continuous u → Continuous up → Continuous v → Continuous vp →
          IntegrableOn (fun z => corrTailH2dR cMax u up v vp z (x - z) (y - z)) (Icc (0 : ℝ) (min x y)) := by
        intro u up v vp hu hup hv hvp
        let F : ℝ → ℝ → ℝ := fun z r =>
          -(1 / 2 : ℝ) * (v (r + (x - z)) * up (r + (y - z)) + vp (r + (x - z)) * u (r + (y - z))) +
          (1 / 4 : ℝ) * ((∫ a in Icc (0 : ℝ) (x - z), up (r + a) * vp (r + (x - z) + (y - z) - a)) -
            (∫ a in Icc (0 : ℝ) (x - z), vp (r + a) * up (r + (x - z) + (y - z) - a))) +
          (1 / 4 : ℝ) * ((∫ a in Icc (0 : ℝ) (y - z), vp (r + a) * up (r + (x - z) + (y - z) - a)) -
            (∫ a in Icc (0 : ℝ) (y - z), up (r + a) * vp (r + (x - z) + (y - z) - a)))
        have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
          have c1 : Continuous (fun p : ℝ × ℝ => ∫ a in Icc (0 : ℝ) (x - p.1), up (p.2 + a) * vp (p.2 + (x - p.1) + (y - p.1) - a)) :=
            continuous_setIntegral_Icc_var
              ((hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + q.2)).mul
                (hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (x - q.1.1) + (y - q.1.1) - q.2)))
              (by fun_prop)
          have c2 : Continuous (fun p : ℝ × ℝ => ∫ a in Icc (0 : ℝ) (x - p.1), vp (p.2 + a) * up (p.2 + (x - p.1) + (y - p.1) - a)) :=
            continuous_setIntegral_Icc_var
              ((hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + q.2)).mul
                (hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (x - q.1.1) + (y - q.1.1) - q.2)))
              (by fun_prop)
          have c3 : Continuous (fun p : ℝ × ℝ => ∫ a in Icc (0 : ℝ) (y - p.1), vp (p.2 + a) * up (p.2 + (x - p.1) + (y - p.1) - a)) :=
            continuous_setIntegral_Icc_var
              ((hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + q.2)).mul
                (hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (x - q.1.1) + (y - q.1.1) - q.2)))
              (by fun_prop)
          have c4 : Continuous (fun p : ℝ × ℝ => ∫ a in Icc (0 : ℝ) (y - p.1), up (p.2 + a) * vp (p.2 + (x - p.1) + (y - p.1) - a)) :=
            continuous_setIntegral_Icc_var
              ((hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + q.2)).mul
                (hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (x - q.1.1) + (y - q.1.1) - q.2)))
              (by fun_prop)
          dsimp only [F]
          fun_prop
        have hcontG : Continuous (fun z => ∫ r in Ioc (0 : ℝ) cMax, if z < r then F z r else 0) :=
          continuous_setIntegral_Ioc_ite_lt hF_cont
        refine hcontG.integrableOn_Icc.congr_fun (fun z hz => ?_) measurableSet_Icc
        have hxz : 0 ≤ x - z := by linarith [hz.2, min_le_left x y]
        have hyz : 0 ≤ y - z := by linarith [hz.2, min_le_right x y]
        unfold corrTailH2dR
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · simp only [hzr, ↓reduceIte]
          unfold probe2H2dR
          rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hyz, conv1DxR_shift_eq_Icc _ _ _ _ _ hyz,
            conv1DyR_shift_eq_Icc _ _ _ _ _ hxz, conv1DyR_shift_eq_Icc _ _ _ _ _ hxz]
          rfl
        · simp [hzr]
      exact (abs_setIntegral_Icc_sub_le_const hm0 (by positivity)
        (hcont_H b bp e ep hb hbp he hep) (hcont_H b' bp' e' ep' hb' hbp' he' hep') hth_pt).trans
        (mul_le_mul_of_nonneg_right hmα (by positivity))
    have hbr3 : |((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp e y (x - y) else 0) +
          (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b ep x (y - x) else 0)) -
        ((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp' e' y (x - y) else 0) +
          (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b' ep' x (y - x) else 0))| ≤
        (1 / 2 : ℝ) * cMax * (C_bpe + C_bep) := by
      rcases le_or_gt y x with hyx | hxy
      · have h1 : 0 ≤ y ∧ 0 ≤ x - y := ⟨hy.1, by linarith⟩
        have h2 : ¬(0 ≤ x ∧ 0 < y - x) := fun h => by linarith [h.2]
        simp only [h1.1, h1.2, h2, and_self, ↓reduceIte, mul_zero, add_zero]
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hb := htc_bpe y (x - y) (by linarith) (by linarith [hx.2, hy.1])
        have hnn : 0 ≤ cMax * C_bep := mul_nonneg hcMax hC_bep0
        linarith
      · have h1 : ¬(0 ≤ y ∧ 0 ≤ x - y) := fun h => by linarith [h.2]
        have h2 : 0 ≤ x ∧ 0 < y - x := ⟨hx.1, by linarith⟩
        simp only [h1, h2.1, h2.2, and_self, ↓reduceIte, mul_zero, zero_add]
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hb := htc_bep x (y - x) (by linarith) (by linarith [hy.2, hx.1])
        have hnn : 0 ≤ cMax * C_bpe := mul_nonneg hcMax hC_bpe0
        linarith
    have hsp : ∀ a1 a2 a3 d1 d2 d3 : ℝ, (a1 + a2 + a3) - (d1 + d2 + d3) = ((a1 + a2) - (d1 + d2)) + (a3 - d3) :=
      fun _ _ _ _ _ _ => by ring
    rw [hsp]
    have h1 := abs_add_le
      (((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp e y (x - y) else 0) +
        (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b ep x (y - x) else 0)) -
       ((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp' e' y (x - y) else 0) +
        (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b' ep' x (y - x) else 0)))
      ((∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0) -
       (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b' bp' e' ep' z (x - z) (y - z) else 0))
    linarith
  -- === LINE 4 ===
  have hL4 : |probe2Line4R_trunc cMax b bp e ep x y - probe2Line4R_trunc cMax b' bp' e' ep' x y| ≤
      cMax * P_be + C_be + cMax * (C_bpe + C_bep) + (1 / 2 : ℝ) * α * cMax * C_bpep := by
    unfold probe2Line4R_trunc
    have h4a : |(∫ r in Ioc (0 : ℝ) cMax, probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) x y) -
        (∫ r in Ioc (0 : ℝ) cMax, probe2G2dR (shift1DR b' r) (shift1DR bp' r) (shift1DR e' r) (shift1DR ep' r) x y)| ≤
        C_be + (1 / 2 : ℝ) * cMax * (C_bpe + C_bep) + (1 / 4 : ℝ) * α * cMax * C_bpep := by
      have hspG : ∀ (u up v vp : ℝ → ℝ), Continuous u → Continuous up → Continuous v → Continuous vp →
          (∫ r in Ioc (0 : ℝ) cMax, probe2G2dR (shift1DR u r) (shift1DR up r) (shift1DR v r) (shift1DR vp r) x y) =
          (∫ r in Icc (0 : ℝ) cMax, u (y + r) * v (x + r)) +
          (∫ r in Ioc (0 : ℝ) cMax,
            (1 / 2 : ℝ) * conv1DxR (shift1DR v r) (sumArg2DR (shift1DR up r)) x y +
            (1 / 2 : ℝ) * conv1DyR (shift1DR u r) (sumArg2DR (shift1DR vp r)) x y +
            (1 / 4 : ℝ) * conv2DR (sumArg2DR (shift1DR up r)) (sumArg2DR (shift1DR vp r)) x y) := by
        intro u up v vp hu hup hv hvp
        have hc1 : Continuous (fun r => conv1DxR (shift1DR v r) (sumArg2DR (shift1DR up r)) x y) := by
          simp_rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hy.1]
          exact continuous_setIntegral_Icc ((hv.comp (by fun_prop)).mul (hup.comp (by fun_prop)))
        have hc2 : Continuous (fun r => conv1DyR (shift1DR u r) (sumArg2DR (shift1DR vp r)) x y) := by
          simp_rw [conv1DyR_shift_eq_Icc _ _ _ _ _ hx.1]
          exact continuous_setIntegral_Icc ((hu.comp (by fun_prop)).mul (hvp.comp (by fun_prop)))
        have hc3 : Continuous (fun r => conv2DR (sumArg2DR (shift1DR up r)) (sumArg2DR (shift1DR vp r)) x y) := by
          simp_rw [conv2DR_shift_eq_Icc]
          have hinner : Continuous (fun p : ℝ × ℝ => ∫ b0 in Icc (0 : ℝ) y, up (p.1 + p.2 + b0) * vp (p.1 + x + y - p.2 - b0)) :=
            continuous_setIntegral_Icc_var
              ((hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.1.2 + q.2)).mul
                (hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + x + y - q.1.2 - q.2)))
              continuous_const
          exact continuous_setIntegral_Icc hinner
        have hi_p : IntegrableOn (fun r => u (y + r) * v (x + r)) (Ioc (0 : ℝ) cMax) :=
          ((hu.comp (by fun_prop)).mul (hv.comp (by fun_prop))).integrableOn_Ioc
        have hi_c : IntegrableOn (fun r =>
            (1 / 2 : ℝ) * conv1DxR (shift1DR v r) (sumArg2DR (shift1DR up r)) x y +
            (1 / 2 : ℝ) * conv1DyR (shift1DR u r) (sumArg2DR (shift1DR vp r)) x y +
            (1 / 4 : ℝ) * conv2DR (sumArg2DR (shift1DR up r)) (sumArg2DR (shift1DR vp r)) x y) (Ioc (0 : ℝ) cMax) :=
          (by fun_prop : Continuous _).integrableOn_Ioc
        rw [← setIntegral_Ioc_eq_Icc, ← integral_add hi_p hi_c]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        unfold probe2G2dR
        have hs0 : shift1DR v r x * shift1DR u r y = u (y + r) * v (x + r) := by
          unfold shift1DR; rw [mul_comm, add_comm r y, add_comm r x]
        rw [hs0]; ring
      rw [hspG b bp e ep hb hbp he hep, hspG b' bp' e' ep' hb' hbp' he' hep']
      have hp1 := abs_setIntegral_Icc_add_add_sub_le hb he hb' he' hdb hde hLe hLb' heb0 hee0
        (a := 0) (b := cMax) (s1 := y) (s2 := x)
        (by linarith [hy.1]) (by linarith [hy.2]) (by linarith [hx.1]) (by linarith [hx.2])
      have hc_int : |(∫ r in Ioc (0 : ℝ) cMax,
            (1 / 2 : ℝ) * conv1DxR (shift1DR e r) (sumArg2DR (shift1DR bp r)) x y +
            (1 / 2 : ℝ) * conv1DyR (shift1DR b r) (sumArg2DR (shift1DR ep r)) x y +
            (1 / 4 : ℝ) * conv2DR (sumArg2DR (shift1DR bp r)) (sumArg2DR (shift1DR ep r)) x y) -
          (∫ r in Ioc (0 : ℝ) cMax,
            (1 / 2 : ℝ) * conv1DxR (shift1DR e' r) (sumArg2DR (shift1DR bp' r)) x y +
            (1 / 2 : ℝ) * conv1DyR (shift1DR b' r) (sumArg2DR (shift1DR ep' r)) x y +
            (1 / 4 : ℝ) * conv2DR (sumArg2DR (shift1DR bp' r)) (sumArg2DR (shift1DR ep' r)) x y)| ≤
          cMax * ((1 / 2 : ℝ) * C_bpe + (1 / 2 : ℝ) * C_bep + (1 / 4 : ℝ) * α * C_bpep) := by
        have hi : ∀ (u up v vp : ℝ → ℝ), Continuous u → Continuous up → Continuous v → Continuous vp →
            IntegrableOn (fun r =>
              (1 / 2 : ℝ) * conv1DxR (shift1DR v r) (sumArg2DR (shift1DR up r)) x y +
              (1 / 2 : ℝ) * conv1DyR (shift1DR u r) (sumArg2DR (shift1DR vp r)) x y +
              (1 / 4 : ℝ) * conv2DR (sumArg2DR (shift1DR up r)) (sumArg2DR (shift1DR vp r)) x y)
              (Ioc (0 : ℝ) cMax) := by
          intro u up v vp hu hup hv hvp
          have hc1 : Continuous (fun r => conv1DxR (shift1DR v r) (sumArg2DR (shift1DR up r)) x y) := by
            simp_rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hy.1]
            exact continuous_setIntegral_Icc ((hv.comp (by fun_prop)).mul (hup.comp (by fun_prop)))
          have hc2 : Continuous (fun r => conv1DyR (shift1DR u r) (sumArg2DR (shift1DR vp r)) x y) := by
            simp_rw [conv1DyR_shift_eq_Icc _ _ _ _ _ hx.1]
            exact continuous_setIntegral_Icc ((hu.comp (by fun_prop)).mul (hvp.comp (by fun_prop)))
          have hc3 : Continuous (fun r => conv2DR (sumArg2DR (shift1DR up r)) (sumArg2DR (shift1DR vp r)) x y) := by
            simp_rw [conv2DR_shift_eq_Icc]
            have hinner : Continuous (fun p : ℝ × ℝ => ∫ b0 in Icc (0 : ℝ) y, up (p.1 + p.2 + b0) * vp (p.1 + x + y - p.2 - b0)) :=
              continuous_setIntegral_Icc_var
                ((hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.1.2 + q.2)).mul
                  (hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + x + y - q.1.2 - q.2)))
                continuous_const
            exact continuous_setIntegral_Icc hinner
          exact (by fun_prop : Continuous _).integrableOn_Ioc
        refine abs_setIntegral_Ioc_sub_le_const hcMax (by positivity)
          (hi b bp e ep hb hbp he hep) (hi b' bp' e' ep' hb' hbp' he' hep') ?_
        intro r hr
        have hsum : r + x + y ≤ L := by linarith [hr.2, hx.2, hy.2]
        have b1 := hconv1Dx_ebp r x y hr.1.le hx.1 hy.1 hsum
        have b2 := hconv1Dy_bep r x y hr.1.le hx.1 hy.1 hsum
        have b3 := hconv2D_bpep r x y hr.1.le hx.1 hx.2 hy.1 hsum
        have hsp : ∀ a1 a2 a3 d1 d2 d3 : ℝ,
            ((1 / 2 : ℝ) * a1 + (1 / 2 : ℝ) * a2 + (1 / 4 : ℝ) * a3) -
            ((1 / 2 : ℝ) * d1 + (1 / 2 : ℝ) * d2 + (1 / 4 : ℝ) * d3) =
            (1 / 2 : ℝ) * (a1 - d1) + (1 / 2 : ℝ) * (a2 - d2) + (1 / 4 : ℝ) * (a3 - d3) := fun _ _ _ _ _ _ => by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith
      have hsp : ∀ a1 a2 d1 d2 : ℝ, (a1 + a2) - (d1 + d2) = (a1 - d1) + (a2 - d2) := fun _ _ _ _ => by ring
      rw [hsp]
      exact (abs_add_le _ _).trans (by linarith)
    have h4b : |(∫ r in Ioc (0 : ℝ) cMax,
          if 0 ≤ x - r ∧ 0 ≤ y - r then
            probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r) else 0) -
        (∫ r in Ioc (0 : ℝ) cMax,
          if 0 ≤ x - r ∧ 0 ≤ y - r then
            probe2G2dR (shift1DR b' r) (shift1DR bp' r) (shift1DR e' r) (shift1DR ep' r) (x - r) (y - r) else 0)| ≤
        cMax * (P_be + (1 / 2 : ℝ) * C_bpe + (1 / 2 : ℝ) * C_bep + (1 / 4 : ℝ) * α * C_bpep) := by
      have hi : ∀ (u up v vp : ℝ → ℝ), Continuous u → Continuous up → Continuous v → Continuous vp →
          IntegrableOn (fun r => if 0 ≤ x - r ∧ 0 ≤ y - r then
            probe2G2dR (shift1DR u r) (shift1DR up r) (shift1DR v r) (shift1DR vp r) (x - r) (y - r) else 0)
            (Ioc (0 : ℝ) cMax) := by
        intro u up v vp hu hup hv hvp
        let G : ℝ → ℝ := fun r =>
          v x * u y +
          (1 / 2 : ℝ) * (∫ a in Icc (0 : ℝ) (x - r), v (r + a) * up (x + y - r - a)) +
          (1 / 2 : ℝ) * (∫ b0 in Icc (0 : ℝ) (y - r), u (r + b0) * vp (x + y - r - b0)) +
          (1 / 4 : ℝ) * (∫ a in Icc (0 : ℝ) (x - r), ∫ b0 in Icc (0 : ℝ) (y - r), up (r + a + b0) * vp (x + y - r - a - b0))
        have hG_cont : Continuous G := by
          have c1 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - r), v (r + a) * up (x + y - r - a)) :=
            continuous_setIntegral_Icc_var
              ((hv.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hup.comp (by fun_prop : Continuous fun p : ℝ × ℝ => x + y - p.1 - p.2)))
              (by fun_prop)
          have c2 : Continuous (fun r => ∫ b0 in Icc (0 : ℝ) (y - r), u (r + b0) * vp (x + y - r - b0)) :=
            continuous_setIntegral_Icc_var
              ((hu.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2)).mul
                (hvp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => x + y - p.1 - p.2)))
              (by fun_prop)
          have c3_in : Continuous (fun p : ℝ × ℝ => ∫ b0 in Icc (0 : ℝ) (y - p.1), up (p.1 + p.2 + b0) * vp (x + y - p.1 - p.2 - b0)) :=
            continuous_setIntegral_Icc_var
              ((hup.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.1.2 + q.2)).mul
                (hvp.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => x + y - q.1.1 - q.1.2 - q.2)))
              (by fun_prop)
          have c3 : Continuous (fun r => ∫ a in Icc (0 : ℝ) (x - r), ∫ b0 in Icc (0 : ℝ) (y - r), up (r + a + b0) * vp (x + y - r - a - b0)) :=
            continuous_setIntegral_Icc_var c3_in (by fun_prop)
          dsimp only [G]
          fun_prop
        have hiG : IntegrableOn (Set.indicator (Iic (min x y)) G) (Ioc (0 : ℝ) cMax) :=
          hG_cont.integrableOn_Ioc.indicator (measurableSet_Iic (a := min x y))
        refine hiG.congr_fun (fun r _ => ?_) measurableSet_Ioc
        by_cases hrm : r ≤ min x y
        · have hxr : 0 ≤ x - r := by linarith [le_min_iff.mp hrm |>.1]
          have hyr : 0 ≤ y - r := by linarith [le_min_iff.mp hrm |>.2]
          simp only [Set.indicator, Set.mem_Iic, hrm, hxr, hyr, and_self, ↓reduceIte]
          unfold probe2G2dR
          rw [conv1DxR_shift_eq_Icc _ _ _ _ _ hyr, conv1DyR_shift_eq_Icc _ _ _ _ _ hxr, conv2DR_shift_eq_Icc]
          unfold shift1DR
          have hrx : r + (x - r) = x := by ring
          have hry : r + (y - r) = y := by ring
          have hxyr' : x + (y - r) = x + y - r := by ring
          simp only [hrx, hry, hxyr', G]
        · have hnot : ¬(0 ≤ x - r ∧ 0 ≤ y - r) := fun h => hrm (le_min (by linarith [h.1]) (by linarith [h.2]))
          simp only [Set.indicator, Set.mem_Iic, hrm, hnot, ↓reduceIte]
      refine abs_setIntegral_Ioc_sub_le_const hcMax (by positivity)
        (hi b bp e ep hb hbp he hep) (hi b' bp' e' ep' hb' hbp' he' hep') ?_
      intro r hr
      by_cases hxyr : 0 ≤ x - r ∧ 0 ≤ y - r
      · simp only [hxyr.1, hxyr.2, and_self, ↓reduceIte]
        have hsum : r + (x - r) + (y - r) ≤ L := by linarith [hr.1, hx.2, hy.2]
        have hxrα : x - r ≤ α := by linarith [hr.1, hx.2]
        have b0 : |shift1DR e r (x - r) * shift1DR b r (y - r) - shift1DR e' r (x - r) * shift1DR b' r (y - r)| ≤ P_be := by
          unfold shift1DR
          have hrx : r + (x - r) = x := by ring
          have hry : r + (y - r) = y := by ring
          rw [hrx, hry]
          exact hprod_be y x ⟨hy.1, by linarith [hy.2]⟩ ⟨hx.1, by linarith [hx.2]⟩
        have b1 := hconv1Dx_ebp r (x - r) (y - r) hr.1.le hxyr.1 hxyr.2 hsum
        have b2 := hconv1Dy_bep r (x - r) (y - r) hr.1.le hxyr.1 hxyr.2 hsum
        have b3 := hconv2D_bpep r (x - r) (y - r) hr.1.le hxyr.1 hxrα hxyr.2 hsum
        unfold probe2G2dR
        have hsp : ∀ a0 a1 a2 a3 d0 d1 d2 d3 : ℝ,
            (a0 + (1 / 2 : ℝ) * a1 + (1 / 2 : ℝ) * a2 + (1 / 4 : ℝ) * a3) -
            (d0 + (1 / 2 : ℝ) * d1 + (1 / 2 : ℝ) * d2 + (1 / 4 : ℝ) * d3) =
            (a0 - d0) + (1 / 2 : ℝ) * (a1 - d1) + (1 / 2 : ℝ) * (a2 - d2) + (1 / 4 : ℝ) * (a3 - d3) :=
          fun _ _ _ _ _ _ _ _ => by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith
      · simp only [hxyr, ↓reduceIte, sub_self, abs_zero]
        positivity
    have hsp : ∀ a1 a2 d1 d2 : ℝ, (a1 - a2) - (d1 - d2) = (a1 - d1) - (a2 - d2) := fun _ _ _ _ => by ring
    rw [hsp]
    exact (abs_sub _ _).trans (by linarith)
  -- === SUM LINES 1–4 ===
  unfold probe2KernelR_trunc
  have hsp : ∀ a1 a2 a3 a4 d1 d2 d3 d4 : ℝ,
      (a1 + a2 + a3 + a4) - (d1 + d2 + d3 + d4) =
      (a1 - d1) + (a2 - d2) + (a3 - d3) + (a4 - d4) := fun _ _ _ _ _ _ _ _ => by ring
  rw [hsp]
  have h1 := abs_add_le
    ((probe2Line1R b e ep x y - probe2Line1R b' e' ep' x y) +
     (probe2Line2R_trunc cMax bp ep x y - probe2Line2R_trunc cMax bp' ep' x y) +
     (probe2Line3R_trunc cMax b bp e ep x y - probe2Line3R_trunc cMax b' bp' e' ep' x y))
    (probe2Line4R_trunc cMax b bp e ep x y - probe2Line4R_trunc cMax b' bp' e' ep' x y)
  have h2 := abs_add_le
    ((probe2Line1R b e ep x y - probe2Line1R b' e' ep' x y) +
     (probe2Line2R_trunc cMax bp ep x y - probe2Line2R_trunc cMax bp' ep' x y))
    (probe2Line3R_trunc cMax b bp e ep x y - probe2Line3R_trunc cMax b' bp' e' ep' x y)
  have h3 := abs_add_le
    (probe2Line1R b e ep x y - probe2Line1R b' e' ep' x y)
    (probe2Line2R_trunc cMax bp ep x y - probe2Line2R_trunc cMax bp' ep' x y)
  linarith

end

end TruthMines.UnconditionalPrimeGaps
