module

public import TruthMines.NegativeSimplex.Laplace

/-!
# The Gaussian noise form
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def second (r : ℝ) (p : E × E) : E := r • p.1 + √(1-r^2) • p.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scale (r : ℝ) (u : E) : ‖r • u‖^2 = r^2 * ‖u‖^2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem pair_laplace (u v : E) :
    (∫ p : E × E, exp (⟪p.1,u⟫ + ⟪p.2,v⟫) ∂(γ).prod γ) =
    exp ((‖u‖^2 + ‖v‖^2)/2) := by
  simp_rw [Real.exp_add]
  rw [integral_prod_mul (fun x => exp ⟪x,u⟫) (fun x => exp ⟪x,v⟫), std_laplace,
    std_laplace, ← exp_add, add_div]

theorem second_preserving {r : ℝ} (hr : r^2 ≤ 1) :
    MeasurePreserving (second r) ((γ).prod γ) γ := by
  have hm : Measurable (second (E := E) r) := by unfold second; fun_prop
  refine ⟨hm, Eq.symm (laplace_ext laplace_int ?_)⟩
  intro u
  rw [integral_map hm.aemeasurable (by fun_prop), std_laplace]
  have he (p : E × E) :
      ⟪second r p, u⟫ = ⟪p.1,r • u⟫ + ⟪p.2,√(1-r^2) • u⟫ := by
    simp [second, inner_add_left, real_inner_smul_left, real_inner_smul_right]
  simp_rw [he]
  rw [pair_laplace, scale, scale, sq_sqrt (sub_nonneg.mpr hr)]
  ring_nf

/-- Integrating with two independent standard Gaussians forms a pair with correlation r. -/
def cross (r : ℝ) (f g : E → ℝ) :=
  ∫ p : E × E, f p.1 * g (second r p) ∂(γ).prod γ

theorem wick_cross {r : ℝ} (hr : r^2 ≤ 1) (u v : E) :
    cross r (wick u) (wick v) = exp (r * ⟪u,v⟫) := by
  have he (p : E × E) : wick u p.1 * wick v (second r p) =
      exp (-‖u‖^2/2 + -‖v‖^2/2) * exp (⟪p.1,u+r • v⟫ + ⟪p.2,√(1-r^2) • v⟫) := by
    simp only [wick, second, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, Real.exp_add]
    ring
  unfold cross
  simp_rw [he]
  rw [integral_const_mul, pair_laplace, ← exp_add, norm_add_sq_real, real_inner_smul_right,
    scale, scale, sq_sqrt (sub_nonneg.mpr hr)]
  congr 1
  ring

def left : Space E →ₗᵢ[ℝ] Lp ℝ 2 ((γ).prod γ) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

def right {r : ℝ} (hr : r^2 ≤ 1) : Space E →ₗᵢ[ℝ] Lp ℝ 2 ((γ).prod γ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (second r) (second_preserving hr)

theorem cross_eq {r : ℝ} (hr : r^2 ≤ 1) (f g : Space E) {u v : E → ℝ}
    (hu : (f : E → ℝ) =ᵐ[γ] u) (hv : (g : E → ℝ) =ᵐ[γ] v) :
    ⟪left f,right hr g⟫ = cross r u v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hl : (left f : E × E → ℝ) =ᵐ[(γ).prod γ] u ∘ Prod.fst :=
    (Lp.coeFn_compMeasurePreserving f measurePreserving_fst).trans
      (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hu)
  have hk : (right hr g : E × E → ℝ) =ᵐ[(γ).prod γ] v ∘ second r :=
    (Lp.coeFn_compMeasurePreserving g (second_preserving hr)).trans
      ((second_preserving hr).quasiMeasurePreserving.ae_eq_comp hv)
  filter_upwards [hl,hk] with p hp hq
  rw [hp, hq, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

omit [BorelSpace E] in
theorem dot_eq (f g : Space E) {u v : E → ℝ}
    (hu : (f : E → ℝ) =ᵐ[γ] u) (hv : (g : E → ℝ) =ᵐ[γ] v) :
    ⟪f,g⟫ = ∫ x, u x * v x ∂γ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
