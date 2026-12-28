module

public import TruthMines.Results.PolynomialPegs.Phase

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {δ T M μ : ℝ} {r θ f : ℝ → ℝ} {B : Weights ι}
    {τ : B.Tolerance δ} {P : Pattern f B.p B.q τ.ρ T (margin ι M) μ}

def clock (P : Pattern f B.p B.q τ.ρ T (margin ι M) μ) (a : ℝ) :=
  ((1-a)*P.x + (1+a)*P.y)/2

omit [DecidableEq ι] in
theorem clock_mem {a : ℝ} (ha : |a| ≤ 1) : clock P a ∈ uIcc P.x P.y := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  unfold clock
  rw [mem_uIcc]
  rcases le_total P.x P.y with h|h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

structure Times (P : Pattern f B.p B.q τ.ρ T (margin ι M) μ) where
  c : ι → ℝ
  short : ∀ i, |c i| + phaseRadius M + M ≤ margin ι M
  sep : ∀ i j, i ≠ j → 2 * phaseRadius M < |c i - c j|

namespace Times
variable (D : Times P)

def run (x : Option ι → ℝ) (i : ι) :=
  clock P (x none) + B.offset τ P i + D.c i + phaseRadius M * x (some i)

theorem run_cont (i : ι) : Continuous (fun x => D.run x i) := by
  unfold run clock
  fun_prop

theorem fit (hm : 0 ≤ M) {x : Option ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (i : ι) :
    |D.run x i - (clock P (x none) + B.offset τ P i)| + M ≤ margin ι M := by
  unfold run
  rw [show ∀ z c r : ℝ, z+c+r-z = c+r by intros; ring]
  have h1 := mul_le_mul_of_nonneg_left (hx (some i)) (phaseRadius_pos hm).le
  have h2 := abs_add_le (D.c i) (phaseRadius M * x (some i))
  rw [abs_mul, abs_of_pos (phaseRadius_pos hm)] at h2
  linarith [D.short i]

theorem after (hm : 0 ≤ M) {x : Option ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (i : ι) :
    T ≤ D.run x i := by
  have hh := abs_le.mp (le_sub_iff_add_le.mpr (D.fit hm hx i))
  have hs := (P.safe _ (clock_mem (hx none))).1
  have h1 := (B.offset_bounds τ P (margin_pos ι hm) i).1
  linarith

theorem distinct (hm : 0 ≤ M) {x : Option ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    Function.Injective (D.run x) := by
  intro i j he
  by_contra hn
  by_cases ho : B.offset τ P i = B.offset τ P j
  · have hh1 := mul_le_mul_of_nonneg_left (hx (some i)) (phaseRadius_pos hm).le
    have hh2 := mul_le_mul_of_nonneg_left (hx (some j)) (phaseRadius_pos hm).le
    have h1 := abs_le.mp (show |phaseRadius M*x (some i)| ≤ phaseRadius M by
      rw [abs_mul,abs_of_pos (phaseRadius_pos hm)]; simpa using hh1)
    have h2 := abs_le.mp (show |phaseRadius M*x (some j)| ≤ phaseRadius M by
      rw [abs_mul,abs_of_pos (phaseRadius_pos hm)]; simpa using hh2)
    unfold run at he
    apply (D.sep i j hn).not_ge
    apply abs_le.mpr
    constructor <;> linarith
  · have h1 := abs_le.mp (le_sub_iff_add_le.mpr (D.fit hm hx i))
    have h2 := abs_le.mp (le_sub_iff_add_le.mpr (D.fit hm hx j))
    apply (B.spread τ P (margin_pos ι hm) ho).not_ge
    apply abs_le.mpr
    constructor <;> linarith

def measure (r : ℝ → ℝ) (x : Option ι → ℝ) (i : ι) := r (D.run x i) ^ 2

def relative (r : ℝ → ℝ) (x : Option ι → ℝ) (i : ι) :=
  D.measure r x i / f (clock P (x none))

theorem bands (h : Winding r θ f M μ) (hT : 0 ≤ T) {x : Option ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    B.InBands τ P (clock P (x none)) (D.measure r x) := by
  intro i
  have hh := abs_le.mp (le_sub_iff_add_le.mpr (D.fit h.width hx i))
  have hr := h.radius _ (hT.trans (D.after h.width hx i))
  exact ⟨(mul_le_mul_of_nonneg_left (h.slow.anti (by linarith)) h.gain.le).trans hr.1, hr.2.trans (h.slow.anti (by linarith))⟩

theorem relative_cont (h : Winding r θ f M μ) : Continuous (D.relative r) := by
  apply continuous_pi
  intro i
  exact ((h.rad.comp (D.run_cont i)).pow 2).div
    (h.slow.cont.comp (show Continuous (fun x : Option ι → ℝ => clock P (x none)) by
      unfold clock; fun_prop)) (fun x => (h.slow.pos _).ne')

end Times

end TruthMines.PolynomialPegs
