module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettAbsolute
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit
import Mathlib.Tactic

/-!
# Bennett prices on an exact two-slab representation

The common chord estimate is a single integrated square on each
one-copy slab. It can be obtained by using the absolute Fourier
multipliers on the divided time link and retaining the same
one-step kernel on the rest.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

open MidbandAffinity SlabContrast WilsonSlabExit

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {Q : Pair} {L R : X × Y → ℝ}

local notation "ρ" => Measure.prod (Measure.prod μ ν) (Measure.prod μ ν)
local notation "a" => twin L
local notation "b" => ((twin L) ∘ swapBand)
local notation "c" => twin R
local notation "d" => ((twin R) ∘ swapBand)

theorem stage (h : EndLaw μ ν Q L R) (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z) :
    Stage ρ swapBand a c (Q.small^2) Q.big := by
  refine ⟨preserve_swapBand,swap_swap,(h.mf.comp measurable_fst).mul (h.mf.comp measurable_snd),
    (h.mg.comp measurable_fst).mul (h.mg.comp measurable_snd),
    fun _ => mul_pos (hl _) (hl _),fun _ => mul_pos (hr _) (hr _),
    pow_pos Q.s _,Q.b,?_,h.full.2⟩
  have he : (fun x => a x*c x) = fun x => short L R x.1 * short L R x.2 := by
    ext
    unfold twin short
    ring
  rw [he,integral_prod_mul,h.brief.2,sq]

def Close (μ : Measure X) (ν : Measure Y) (Q : Pair) (L : X × Y → ℝ) : Prop :=
  Integrable (fun x => L x ^ 2) (μ.prod ν) ∧
  (1-1e-9)*(∫ x, L x ^ 2 ∂μ.prod ν) ≤ Q.small

theorem Close.twin (h : Close μ ν Q L) : Integrable (fun x => (a x)^2) ρ ∧
    (1-1e-9)^2 * (∫ x, (a x)^2 ∂ρ) ≤ Q.small^2 := by
  have he : (fun x => (a x)^2) = fun x => L x.1 ^ 2 * L x.2 ^ 2 := by
    ext
    exact mul_pow _ _ _
  rw [he]
  refine ⟨h.1.mul_prod h.1,?_⟩
  rw [integral_prod_mul (f := fun z => L z ^ 2) (g := fun z => L z ^ 2),← sq,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (integral_nonneg fun x => sq_nonneg _)) h.2 _

omit [SFinite μ] [SFinite ν] in
theorem equal_close (h : EndLaw μ ν Q L L) : Close μ ν Q L := by
  have hs : (fun x => L x^2) = short L L := by ext;exact sq _
  unfold Close
  rw [hs,h.brief.2]
  exact ⟨h.brief.1,mul_le_of_le_one_left Q.s.le (by norm_num)⟩

variable (μ ν Q L R) in
def Bound : Prop :=
  let l := min (expect ρ a c (mark a b)) (expect ρ a c (mark c d))
  0.495 ≤ l ∧
    |cov ρ a c (mark a b) (mark c d)| + Q.big/Q.small^2*|cov ρ b c (mark b a) (mark c d)| ≤
      0.009892*l^2

theorem exact_price (h : EndLaw μ ν Q L R) (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z)
    (ha : Close μ ν Q L) (hb : Close μ ν Q R) (hu : Q.small^2/Q.big ≤ 1.004933^2) :
    Bound μ ν Q L R :=
  (stage h hl hr).relative ((div_le_iff₀ Q.b).mp hu)
    ha.twin.1 hb.twin.1 ha.twin.2 hb.twin.2

theorem identical (h : EndLaw μ ν Q L L) (hl : ∀ z, 0 < L z)
    (hu : Q.small^2/Q.big ≤ 1.004933^2) : Bound μ ν Q L L :=
  exact_price h hl hl (equal_close h) (equal_close h) hu

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
