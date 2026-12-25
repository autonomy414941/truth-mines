module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
import Mathlib.Tactic.NormNum

/-!
# Local Flowbox (Rectifying Coordinates) Theorem

Near any point `x₀` where a smooth (`C^∞`) autonomous vector field `V` on a real Banach space `E`
is nonzero, there exists a splitting `ℝ × ker ℓ ≃L[ℝ] E` (from Hahn–Banach) and a local `C^∞`
diffeomorphism `φ : OpenPartialHomeomorph E (ℝ × ker ℓ)` around `x₀` rectifying `V` to the
constant coordinate vector `(1, 0)`. The local inverse theorem reuses
`TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn`.

We also deduce the finite-dimensional coordinate specialization mapping into any model `ℝ × F`
with `finrank ℝ (ℝ × F) = finrank ℝ E`.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace TruthMines.Core.Analysis.ODE

set_option autoImplicit false

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Local Flowbox (Straightening-Out) Theorem** on a real Banach space.
If `V` is `C^∞` on an open set `U` and `V x₀ ≠ 0` for `x₀ ∈ U`, there exist a continuous linear
functional `ℓ : StrongDual ℝ E` with `ℓ (V x₀) = 1`, a time radius `η > 0`, an open neighborhood
`W` of `0` in `H := ker ℓ`, and a local `C^∞` diffeomorphism `φ : OpenPartialHomeomorph E (ℝ × H)`
such that:

* `x₀ ∈ φ.source ⊆ U`, `φ x₀ = (0, 0)`, and `φ.target = Ioo (-η) η ×ˢ W`;
* `φ` and `φ.symm` are `C^∞` on `φ.source` and `φ.target`;
* `fderiv ℝ φ x (V x) = (1, 0)` for all `x ∈ φ.source`, and
  `fderiv ℝ φ.symm q (1, 0) = V (φ.symm q)` for all `q ∈ φ.target`;
* every integral curve `γ` of `V` staying in `φ.source` satisfies `HasDerivAt (φ ∘ γ) (1, 0) t`. -/
theorem exists_flowbox {V : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hx₀ : x₀ ∈ U) (hV₀ : V x₀ ≠ 0) :
    ∃ (ℓ : StrongDual ℝ E) (_ : ℓ (V x₀) = 1)
      (φ : OpenPartialHomeomorph E (ℝ × LinearMap.ker ℓ.toLinearMap))
      (η : ℝ) (W : Set (LinearMap.ker ℓ.toLinearMap)),
      0 < η ∧ IsOpen W ∧ (0 : LinearMap.ker ℓ.toLinearMap) ∈ W ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      φ.target = Ioo (-η) η ×ˢ W ∧
      ContDiffOn ℝ ∞ (φ : E → ℝ × LinearMap.ker ℓ.toLinearMap) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : ℝ × LinearMap.ker ℓ.toLinearMap → E) φ.target ∧
      (∀ q ∈ φ.target, fderiv ℝ (φ.symm : ℝ × LinearMap.ker ℓ.toLinearMap → E) q (1, 0) =
        V (φ.symm q)) ∧
      (∀ x ∈ φ.source, fderiv ℝ (φ : E → ℝ × LinearMap.ker ℓ.toLinearMap) x (V x) = (1, 0)) ∧
      (∀ {a b t : ℝ} {γ : ℝ → E}, t ∈ Ioo a b →
        (∀ s ∈ Ioo a b, γ s ∈ φ.source ∧ HasDerivAt γ (V (γ s)) s) →
        HasDerivAt (φ ∘ γ) (1, 0) t) := by
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (V x₀) (norm_ne_zero_iff.mpr hV₀)
  let ℓ : StrongDual ℝ E := (‖V x₀‖⁻¹ : ℝ) • g
  have hℓ : ℓ (V x₀) = 1 := by
    simp [ℓ, hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hV₀)]
  let H := LinearMap.ker ℓ.toLinearMap
  have hH_closed : IsClosed (H : Set E) := isClosed_eq ℓ.continuous continuous_const
  have : CompleteSpace H := hH_closed.completeSpace_coe
  let L : (ℝ × H) ≃L[ℝ] E :=
    { toFun := fun q => q.1 • V x₀ + q.2.1
      invFun := fun x => (ℓ x, ⟨x - ℓ x • V x₀, by
        change ℓ (x - ℓ x • V x₀) = 0
        rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]⟩)
      left_inv := fun ⟨t, ⟨y, hy⟩⟩ => by
        have hy0 : ℓ y = 0 := hy
        ext
        · simp [map_add, map_smul, hℓ, hy0]
        · simp [map_add, map_smul, hℓ, hy0]
      right_inv := fun x => by simp
      map_add' := fun p q => by
        change (p.1 + q.1) • V x₀ + (p.2.1 + q.2.1) = (p.1 • V x₀ + p.2.1) + (q.1 • V x₀ + q.2.1)
        rw [add_smul]; abel
      map_smul' := fun c p => by
        change (c * p.1) • V x₀ + c • p.2.1 = c • (p.1 • V x₀ + p.2.1)
        rw [smul_add, smul_smul]
      continuous_toFun :=
        (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)
      continuous_invFun :=
        ℓ.continuous.prodMk ((continuous_id.sub (ℓ.continuous.smul continuous_const)).subtype_mk
          fun x => by
            change ℓ (x - ℓ x • V x₀) = 0
            rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]) }
  obtain ⟨flow, δ, r, hδpos, hrpos, hballU, hflowU, hflow0, hflow_deriv, _hflow_add, _hsemi, hflow_cd⟩ :=
    exists_autonomous_smooth_flow (n := ∞) (by simp) le_rfl hU hV hx₀
  let N : Set (ℝ × H) := Ioo (-(δ / 2)) (δ / 2) ×ˢ {y : H | x₀ + y.1 ∈ ball x₀ (r / 2)}
  have hN_open : IsOpen N :=
    isOpen_Ioo.prod (isOpen_ball.preimage (continuous_const.add continuous_subtype_val))
  have h0N : ((0 : ℝ), (0 : H)) ∈ N :=
    ⟨⟨by linarith, by linarith⟩, by simpa using half_pos hrpos⟩
  let Ψ : ℝ × H → E := fun q => flow q.1 (x₀ + q.2.1)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ N :=
    hflow_cd.comp (contDiff_fst.prodMk (contDiff_const.add (H.subtypeL.contDiff.comp contDiff_snd))).contDiffOn
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        ball_subset_ball (by linarith) hq.2⟩)
  have hΨ_deriv : HasFDerivAt Ψ (L : (ℝ × H) →L[ℝ] E) (0, 0) := by
    have hdiff : DifferentiableAt ℝ Ψ (0, 0) :=
      (hΨ_cd.contDiffAt (hN_open.mem_nhds h0N)).differentiableAt (by simp)
    have hD_time : fderiv ℝ Ψ (0, 0) (1, 0) = V x₀ := by
      have h1 : HasDerivAt (fun s : ℝ => Ψ (s, 0)) (fderiv ℝ Ψ (0, 0) (1, 0)) 0 := by
        have hcurve : HasDerivAt (fun s : ℝ => (s, (0 : H))) ((1 : ℝ), (0 : H)) 0 := by
          have hc := ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk
            (hasDerivAt_const (0 : ℝ) (0 : H)).hasFDerivAt).hasDerivAt
          simpa using hc
        have := hdiff.hasFDerivAt.comp_hasDerivAt 0 hcurve
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun s : ℝ => Ψ (s, 0)) (V x₀) 0 := by
        have hd := hflow_deriv (t := 0) (x := x₀) ⟨by linarith, hδpos⟩ (mem_ball_self hrpos)
        rw [hflow0 (mem_ball_self hrpos)] at hd
        simpa [Ψ] using hd
      exact h1.unique h2
    have hD_space : ∀ y : H, fderiv ℝ Ψ (0, 0) (0, y) = y.1 := by
      intro y
      have h1 : HasDerivAt (fun s : ℝ => Ψ (0, s • y)) (fderiv ℝ Ψ (0, 0) (0, y)) 0 := by
        have hcurve : HasDerivAt (fun s : ℝ => ((0 : ℝ), s • y)) ((0 : ℝ), y) 0 := by
          have hc := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.prodMk
            ((hasDerivAt_id (0 : ℝ)).smul_const y).hasFDerivAt).hasDerivAt
          simpa using hc
        have hdiff0 : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (0, (0 : ℝ) • y) := by simpa using hdiff.hasFDerivAt
        have := hdiff0.comp_hasDerivAt 0 hcurve
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun s : ℝ => Ψ (0, s • y)) y.1 0 := by
        have hbase : HasDerivAt (fun s : ℝ => x₀ + s • y.1) y.1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y.1).const_add x₀
        refine hbase.congr_of_eventuallyEq ?_
        have hmem_ev : ∀ᶠ s : ℝ in 𝓝 0, x₀ + s • y.1 ∈ ball x₀ r :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds (by simpa using hrpos))
        filter_upwards [hmem_ev] with s hs
        exact hflow0 hs
      exact h1.unique h2
    have hDeq : fderiv ℝ Ψ (0, 0) = (L : (ℝ × H) →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      rintro ⟨t, y⟩
      have hsplit : (t, y) = t • ((1 : ℝ), (0 : H)) + (0, y) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, hD_time, hD_space y]
      simp [L]
    rw [← hDeq]
    exact hdiff.hasFDerivAt
  obtain ⟨e, he_eq, h0e, he_sub, he_cd, he_symm_cd⟩ :=
    TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn hN_open hΨ_cd h0N L hΨ_deriv
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.isOpen_iff.mp e.open_source (0, 0) h0e
  let η : ℝ := ρ / 2
  let W : Set H := ball (0 : H) (ρ / 2)
  have hηeq : η = ρ / 2 := rfl
  have hηpos : 0 < η := half_pos hρpos
  have hbox_sub : Ioo (-η) η ×ˢ W ⊆ e.source := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    apply hρsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist t 0 < ρ
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, hηeq], by linarith [ht.2, hηeq]⟩
    · exact (mem_ball.mp hy).trans (by linarith)
  let e' : OpenPartialHomeomorph (ℝ × H) E := e.restrOpen (Ioo (-η) η ×ˢ W) (isOpen_Ioo.prod isOpen_ball)
  let φ : OpenPartialHomeomorph E (ℝ × H) := e'.symm
  have hφ_target : φ.target = Ioo (-η) η ×ˢ W := by
    change e'.source = Ioo (-η) η ×ˢ W
    exact inter_eq_right.mpr hbox_sub
  have h0_target : ((0 : ℝ), (0 : H)) ∈ φ.target := by
    rw [hφ_target]
    exact ⟨⟨by linarith, hηpos⟩, mem_ball_self (half_pos hρpos)⟩
  have hφ_symm_0 : φ.symm (0, 0) = x₀ := by
    change e (0, 0) = x₀
    rw [he_eq]
    simpa [Ψ] using hflow0 (mem_ball_self hrpos)
  have hx₀_src : x₀ ∈ φ.source := by
    rw [← hφ_symm_0]
    exact φ.map_target h0_target
  have hφ_x₀ : φ x₀ = (0, 0) := by
    rw [← hφ_symm_0]
    exact φ.right_inv h0_target
  have hφ_src_U : φ.source ⊆ U := by
    intro x hx
    have hq : φ x ∈ φ.target := φ.map_source hx
    have hqN : φ x ∈ N := he_sub (hbox_sub (hφ_target ▸ hq))
    have hval : flow (φ x).1 (x₀ + (φ x).2.1) ∈ U :=
      hflowU ⟨by linarith [hqN.1.1], by linarith [hqN.1.2]⟩ (ball_subset_ball (by linarith) hqN.2)
    have hrx : φ.symm (φ x) = x := φ.left_inv hx
    change e (φ x) = x at hrx
    rw [he_eq] at hrx
    rwa [← hrx]
  have hφ_cd : ContDiffOn ℝ ∞ (φ : E → ℝ × H) φ.source :=
    he_symm_cd.mono (fun x hx => by
      have hq : φ x ∈ e.source := hbox_sub (hφ_target ▸ φ.map_source hx)
      have := e.map_source hq
      have hrx : e (φ x) = x := φ.left_inv hx
      rwa [hrx] at this)
  have hφ_symm_cd : ContDiffOn ℝ ∞ (φ.symm : ℝ × H → E) φ.target :=
    he_cd.mono (hφ_target ▸ hbox_sub)
  have hrect_symm : ∀ q ∈ φ.target,
      fderiv ℝ (φ.symm : ℝ × H → E) q (1, 0) = V (φ.symm q) := by
    rintro ⟨t, y⟩ hq
    have hqN : (t, y) ∈ N := he_sub (hbox_sub (hφ_target ▸ hq))
    have hq_box : (t, y) ∈ Ioo (-η) η ×ˢ W := hφ_target ▸ hq
    have hdiff : DifferentiableAt ℝ (φ.symm : ℝ × H → E) (t, y) :=
      (hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds hq)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s : ℝ => φ.symm (t + s, y))
        (fderiv ℝ (φ.symm : ℝ × H → E) (t, y) (1, 0)) 0 := by
      have hcurve : HasDerivAt (fun s : ℝ => (t + s, y)) ((1 : ℝ), (0 : H)) 0 := by
        have hc := (((hasDerivAt_id (0 : ℝ)).const_add t).hasFDerivAt.prodMk
          (hasDerivAt_const (0 : ℝ) y).hasFDerivAt).hasDerivAt
        simpa using hc
      have hdiff0 : HasFDerivAt (φ.symm : ℝ × H → E) (fderiv ℝ (φ.symm : ℝ × H → E) (t, y)) (t + 0, y) := by simpa using hdiff.hasFDerivAt
      have := hdiff0.comp_hasDerivAt 0 hcurve
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun s : ℝ => φ.symm (t + s, y)) (V (φ.symm (t, y))) 0 := by
      have hψ_s : ∀ᶠ s : ℝ in 𝓝 0, φ.symm (t + s, y) = flow (t + s) (x₀ + y.1) := by
        have hmem_ev : ∀ᶠ s : ℝ in 𝓝 0, (t + s, y) ∈ Ioo (-η) η ×ˢ W :=
          ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.preimage_mem_nhds
            ((isOpen_Ioo.prod isOpen_ball).mem_nhds (by simpa [W] using hq_box))
        filter_upwards [hmem_ev] with s hs
        change e (t + s, y) = flow (t + s) (x₀ + y.1)
        rw [he_eq]
      have hd0 : HasDerivAt (fun s => flow s (x₀ + y.1)) (V (flow t (x₀ + y.1))) (t + 0) := by
        simpa using hflow_deriv (t := t) (x := x₀ + y.1)
          ⟨by linarith [hqN.1.1], by linarith [hqN.1.2]⟩
          (ball_subset_ball (by linarith) hqN.2)
      have hd := hd0.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
      have hval : φ.symm (t, y) = flow t (x₀ + y.1) := by
        change e (t, y) = flow t (x₀ + y.1)
        rw [he_eq]
      have hd' : HasDerivAt (fun s : ℝ => flow (t + s) (x₀ + y.1)) (V (φ.symm (t, y))) 0 := by
        rw [hval]
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using hd
      exact hd'.congr_of_eventuallyEq hψ_s
    exact h1.unique h2
  have hrect : ∀ x ∈ φ.source, fderiv ℝ (φ : E → ℝ × H) x (V x) = (1, 0) := by
    intro x hx
    have hq : φ x ∈ φ.target := φ.map_source hx
    have h1 : HasFDerivAt (φ : E → ℝ × H) (fderiv ℝ (φ : E → ℝ × H) x) x :=
      ((hφ_cd.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (φ.symm : ℝ × H → E) (fderiv ℝ (φ.symm : ℝ × H → E) (φ x)) (φ x) :=
      ((hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h1' : HasFDerivAt (φ : E → ℝ × H) (fderiv ℝ (φ : E → ℝ × H) x) (φ.symm (φ x)) := by
      rwa [φ.left_inv hx]
    have hcomp := h1'.comp (φ x) h2
    have hid : HasFDerivAt (fun q : ℝ × H => φ (φ.symm q)) (ContinuousLinearMap.id ℝ (ℝ × H)) (φ x) :=
      (hasFDerivAt_id (φ x)).congr_of_eventuallyEq (by
        filter_upwards [φ.open_target.mem_nhds hq] with q' hq'
        exact φ.right_inv hq')
    have heq := congrArg (fun M : (ℝ × H) →L[ℝ] (ℝ × H) => M (1, 0)) (hcomp.unique hid)
    change fderiv ℝ (φ : E → ℝ × H) x (fderiv ℝ (φ.symm : ℝ × H → E) (φ x) (1, 0)) = (1, 0) at heq
    rw [hrect_symm (φ x) hq, φ.left_inv hx] at heq
    exact heq
  refine ⟨ℓ, hℓ, φ, η, W, hηpos, isOpen_ball, mem_ball_self (half_pos hρpos),
    hx₀_src, hφ_src_U, hφ_x₀, hφ_target, hφ_cd, hφ_symm_cd, hrect_symm, hrect, ?_⟩
  intro a b t γ ht hγ
  have hd_φ : HasFDerivAt (φ : E → ℝ × H) (fderiv ℝ (φ : E → ℝ × H) (γ t)) (γ t) :=
    ((hφ_cd.contDiffAt (φ.open_source.mem_nhds (hγ t ht).1)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hd_φ.comp_hasDerivAt t (hγ t ht).2
  rwa [hrect (γ t) (hγ t ht).1] at hcomp

end Banach

section FiniteDimensional

/-- Finite-dimensional coordinate version of the Flowbox theorem: given any finite-dimensional
real normed space `F` with `finrank ℝ (ℝ × F) = finrank ℝ E`, a nonzero `C^∞` vector field `V`
near `x₀` is rectified by a local `C^∞` diffeomorphism into `ℝ × F` to the constant vector `(1, 0)`. -/
theorem exists_flowbox_of_finrank
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ (ℝ × F) = Module.finrank ℝ E)
    {V : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hx₀ : x₀ ∈ U) (hV₀ : V x₀ ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph E (ℝ × F)) (η : ℝ) (W : Set F),
      0 < η ∧ IsOpen W ∧ (0 : F) ∈ W ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      φ.target = Ioo (-η) η ×ˢ W ∧
      ContDiffOn ℝ ∞ (φ : E → ℝ × F) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : ℝ × F → E) φ.target ∧
      (∀ q ∈ φ.target, fderiv ℝ (φ.symm : ℝ × F → E) q (1, 0) = V (φ.symm q)) ∧
      (∀ x ∈ φ.source, fderiv ℝ (φ : E → ℝ × F) x (V x) = (1, 0)) := by
  obtain ⟨ℓ, hℓ, φ₀, η, W₀, hηpos, hW₀, h0W₀, hx₀_src, hsrc_U, hφ₀_x₀, htgt,
    hφ₀_cd, hφ₀_symm_cd, hrect_symm, hrect, _⟩ := exists_flowbox hU hV hx₀ hV₀
  let H := LinearMap.ker ℓ.toLinearMap
  have hrank_H : Module.finrank ℝ H = Module.finrank ℝ F := by
    have h1 : Module.finrank ℝ (ℝ × H) = Module.finrank ℝ E := by
      have hsurj : Function.Surjective ℓ.toLinearMap := fun r =>
        ⟨r • V x₀, by simp [hℓ]⟩
      have hadd := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hadd
      rw [Module.finrank_prod, Module.finrank_self]
      omega
    rw [Module.finrank_prod, Module.finrank_self] at hdim h1
    omega
  let eH : H ≃L[ℝ] F := (LinearEquiv.ofFinrankEq H F hrank_H).toContinuousLinearEquiv
  let eProd : (ℝ × H) ≃L[ℝ] (ℝ × F) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr eH
  let φ : OpenPartialHomeomorph E (ℝ × F) :=
    { toFun := eProd ∘ φ₀
      invFun := φ₀.symm ∘ eProd.symm
      source := φ₀.source
      target := eProd.symm ⁻¹' φ₀.target
      map_source' := fun x hx => by simp [φ₀.map_source hx]
      map_target' := fun q hq => φ₀.map_target hq
      left_inv' := fun x hx => by simp [φ₀.left_inv hx]
      right_inv' := fun q hq => by simp [φ₀.right_inv hq]
      open_source := φ₀.open_source
      open_target := φ₀.open_target.preimage eProd.symm.continuous
      continuousOn_toFun := eProd.continuous.comp_continuousOn φ₀.continuousOn
      continuousOn_invFun := φ₀.continuousOn_invFun.comp eProd.symm.continuous.continuousOn (fun _ h => h) }
  have hφ_src : φ.source = φ₀.source := rfl
  have hφ_coe : (φ : E → ℝ × F) = eProd ∘ φ₀ := rfl
  have hφ_symm_coe : (φ.symm : ℝ × F → E) = φ₀.symm ∘ eProd.symm := rfl
  have hφ_tgt : φ.target = eProd.symm ⁻¹' φ₀.target := rfl
  refine ⟨φ, η, eH '' W₀, hηpos, eH.toHomeomorph.isOpenMap _ hW₀, ⟨0, h0W₀, map_zero eH⟩,
    hφ_src ▸ hx₀_src, hφ_src ▸ hsrc_U,
    by change eProd (φ₀ x₀) = (0, 0); rw [hφ₀_x₀]; simp [eProd], ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨t, y⟩
    change eProd.symm (t, y) ∈ φ₀.target ↔ (t, y) ∈ Ioo (-η) η ×ˢ (eH '' W₀)
    rw [htgt]
    simp only [mem_prod, mem_image]
    constructor
    · rintro ⟨ht, hy⟩
      exact ⟨ht, eH.symm y, hy, eH.apply_symm_apply y⟩
    · rintro ⟨ht, z, hz, rfl⟩
      exact ⟨ht, by simpa [eProd] using hz⟩
  · exact eProd.contDiff.comp_contDiffOn (hφ_src ▸ hφ₀_cd)
  · exact hφ₀_symm_cd.comp eProd.symm.contDiff.contDiffOn (fun q hq => hq)
  · intro q hq
    have hq₀ : eProd.symm q ∈ φ₀.target := hq
    have hd1 : HasFDerivAt (φ₀.symm : ℝ × H → E)
        (fderiv ℝ (φ₀.symm : ℝ × H → E) (eProd.symm q)) (eProd.symm q) :=
      ((hφ₀_symm_cd.contDiffAt (φ₀.open_target.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd1.comp q eProd.symm.hasFDerivAt
    have hfeq : fderiv ℝ (φ.symm : ℝ × F → E) q =
        (fderiv ℝ (φ₀.symm : ℝ × H → E) (eProd.symm q)).comp (eProd.symm : (ℝ × F) →L[ℝ] (ℝ × H)) := by
      rw [hφ_symm_coe]; exact hcomp.fderiv
    rw [hfeq, ContinuousLinearMap.comp_apply]
    have h10 : (eProd.symm : (ℝ × F) →L[ℝ] (ℝ × H)) (1, 0) = (1, 0) := by simp [eProd]
    rw [h10, hrect_symm (eProd.symm q) hq₀]
    rfl
  · intro x hx
    have hx₀' : x ∈ φ₀.source := hφ_src ▸ hx
    have hd1 : HasFDerivAt (φ₀ : E → ℝ × H) (fderiv ℝ (φ₀ : E → ℝ × H) x) x :=
      ((hφ₀_cd.contDiffAt (φ₀.open_source.mem_nhds hx₀')).differentiableAt (by simp)).hasFDerivAt
    have hcomp := eProd.hasFDerivAt.comp x hd1
    have hfeq : fderiv ℝ (φ : E → ℝ × F) x =
        (eProd : (ℝ × H) →L[ℝ] (ℝ × F)).comp (fderiv ℝ (φ₀ : E → ℝ × H) x) := by
      rw [hφ_coe]; exact hcomp.fderiv
    rw [hfeq, ContinuousLinearMap.comp_apply, hrect x hx₀']
    simp [eProd]

end FiniteDimensional

end TruthMines.Core.Analysis.ODE
