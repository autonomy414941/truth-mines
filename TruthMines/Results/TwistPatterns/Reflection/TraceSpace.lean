-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Contraction.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.MapBounds

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate NNReal

namespace TruthMines.Results.TwistPatterns.Reflection

def Idx (ι : Type*) := ι

instance (ι : Type*) : TopologicalSpace (Idx ι) := ⊥

instance (ι : Type*) : DiscreteTopology (Idx ι) := ⟨rfl⟩

abbrev St (ι : Type*) := BoundedContinuousFunction ((Idx ι × Bool) × ℝ) ℂ

lemma slice_continuous {ι : Type*} (k : St ι) (i : ι) (b : Bool) :
    Continuous fun t : ℝ => k ((i, b), t) :=
  k.continuous.comp (continuous_const.prodMk continuous_id)

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def xb (b : Bool) : ℝ := if b then A.P.θ else -A.P.θ

def Dk (b : Bool) (k : St ι) (i : ι) (t : ℝ) : ℂ := (A.Γ.ℓ i t : ℂ) * k ((i, b), t)

def Kset : Set (St ι) :=
  {k | (∀ (i : ι) b t, k ((A.X.bar i, b), -t) = conj (k ((i, b), t))) ∧
    ∀ (i : ι) t, ‖k ((i, true), t) - k ((i, false), t)‖ ≤ 2 * A.P.θ * A.P.r}

lemma Kset_closed : IsClosed A.Kset := by
  have e : A.Kset = (⋂ (i : ι) (b : Bool) (t : ℝ),
      {k : St ι | k ((A.X.bar i, b), -t) = conj (k ((i, b), t))}) ∩
      (⋂ (i : ι) (t : ℝ), {k : St ι | ‖k ((i, true), t) - k ((i, false), t)‖ ≤
        2 * A.P.θ * A.P.r}) := by
    ext k; simp [Kset]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_iInter fun b => isClosed_iInter fun t =>
    isClosed_eq (continuous_eval_const _)
      (Complex.continuous_conj.comp (continuous_eval_const _))).inter
    (isClosed_iInter fun i => isClosed_iInter fun t =>
      isClosed_le ((continuous_eval_const _).sub (continuous_eval_const _)).norm continuous_const)

lemma zero_mem : (0 : St ι) ∈ A.Kset := by
  refine ⟨fun i b t => ?_, fun i t => ?_⟩
  · simp
  · simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
    have := A.P.θ_pos
    have := A.P.r_pos
    positivity

lemma ball_of_mem {k : St ι} (hk : k ∈ A.Kset) : A.Γ.Ball (A.Dk true k) (A.Dk false k) where
  sym_p i t := by
    unfold Dk
    rw [hk.1 i true t, A.Γ.ℓ_bar, A.Γ.ℓ_even, map_mul, Complex.conj_ofReal]
  sym_m i t := by
    unfold Dk
    rw [hk.1 i false t, A.Γ.ℓ_bar, A.Γ.ℓ_even, map_mul, Complex.conj_ofReal]
  diff i t := by
    unfold Dk
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.Γ.ℓ_pos i t).le]
    have := hk.2 i t
    have := A.Γ.ℓ_pos i t
    nlinarith
  cont_p i := (Complex.continuous_ofReal.comp (A.Γ.ℓ_cont i)).mul (slice_continuous k i true)
  cont_m i := (Complex.continuous_ofReal.comp (A.Γ.ℓ_cont i)).mul (slice_continuous k i false)

lemma xb_abs (b : Bool) : |A.xb b| = A.P.θ := by
  unfold xb
  have := A.P.θ_pos
  cases b <;> simp [abs_of_pos this]

lemma lo_lt_xb (b : Bool) : A.lo < A.xb b := by
  have h := A.xb_abs b
  have := A.rc_pos
  rw [A.lo_eq]
  have := neg_abs_le (A.xb b)
  linarith

def phiFun (Dp Dm : ι → ℝ → ℂ) (x : (Idx ι × Bool) × ℝ) : ℂ :=
  A.T Dp Dm x.1.1 (pt (A.xb x.1.2) x.2) / (A.Γ.ℓ x.1.1 x.2 : ℂ)

lemma phiFun_norm (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm)
    (x : (Idx ι × Bool) × ℝ) : ‖A.phiFun Dp Dm x‖ ≤ A.P.r := by
  unfold phiFun
  have hℓ := A.Γ.ℓ_pos x.1.1 x.2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ]
  have := A.T_le hS h x.1.1 (z := pt (A.xb x.1.2) x.2) (by simp; exact (A.lo_lt_xb _).le)
  simpa using this

lemma phiFun_continuous (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) :
    Continuous (A.phiFun Dp Dm) := by
  rw [continuous_prod_of_discrete_left]
  intro a
  unfold phiFun
  have hT : Continuous fun t : ℝ => A.T Dp Dm a.1 (pt (A.xb a.2) t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hO : IsOpen {z : ℂ | A.lo < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : pt (A.xb a.2) t ∈ {z : ℂ | A.lo < z.re} := by
      show A.lo < (pt (A.xb a.2) t).re
      simpa using A.lo_lt_xb a.2
    have hc : Continuous fun t : ℝ => pt (A.xb a.2) t := by unfold pt; fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => pt (A.xb a.2) t) (g := A.T Dp Dm a.1)
      (((A.T_differentiableOn hS h a.1).differentiableAt (hO.mem_nhds hmem)).continuousAt)
      hc.continuousAt
  refine hT.div (Complex.continuous_ofReal.comp (A.Γ.ℓ_cont a.1)) (fun t => ?_)
  exact_mod_cast (A.Γ.ℓ_pos a.1 t).ne'

def phiOf (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) : St ι :=
  BoundedContinuousFunction.mkOfBound ⟨A.phiFun Dp Dm, A.phiFun_continuous hS h⟩ (2 * A.P.r)
    (fun x y => by
      rw [Complex.dist_eq]
      refine (norm_sub_le _ _).trans ?_
      have := A.phiFun_norm hS h x
      have := A.phiFun_norm hS h y
      simp only [ContinuousMap.coe_mk]
      linarith)


end Data
end TruthMines.Results.TwistPatterns.Reflection
