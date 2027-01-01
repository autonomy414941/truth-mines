module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.HorizonMeridian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Ring

/-!
# Boundary Topology, Cut-Point Obstruction, and Bounded-Radius Compactness on `BAll S` (Seam C1)

Proves the five global topological theorems on `BAll S` and `S.slice` needed to classify the
1D boundary rod graph of `BAll S` purely topologically (zero ODEs):

1. `exists_angle_lift_BReg`: every continuous unit-norm `Ψ : BReg S → ℂ` admits a global
   continuous real angle lift `Θ : BReg S → ℝ` (`Ψ b = exp (Θ b * I)`), using
   `instSimplyConnectedBReg S`.
2. `sliceCollar_lincomb_eq_zero_iff` & `sliceCollar_mem_regularExterior_iff`: for `ρ > 0`,
   the Killing rank of `(S.Φ₁, S.Φ₂)` at `S.sliceCollar.map (ρ, q)` matches `(ΦH₁, ΦH₂)` at `q`,
   so `S.sliceCollar.map (ρ, q) ∈ regularExterior S ↔ IsRegularH S q`.
3. `local_BReg_connected_BAll`: every point `y : BAll S` (interior regular, open axis, axis
   corner, or horizon regular/pole) has arbitrarily small open neighborhoods `W ⊆ BAll S` whose
   intersection `W ∩ inclIntToAll S '' BRegSet S` is connected (and nonempty).
4. `no_boundary_path_connecting_sides`: no continuous path in the boundary
   `BAllBdySet S = (inclIntToAll S '' BRegSet S)ᶜ` missing an open axis point `q₀` can connect
   the two sides `z < 0` and `z > 0` of its `OpenAxisSliceChart`.
5. `isCompact_slice_le_radius`: for every `R > S.R_end`, `S.slice \ endRegionOf S.endChart R`
   is compact in `S.M`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped Classical ContDiff Manifold

open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.WeylBlackLens

noncomputable section

/-! ## Section 1: Global Continuous Angle Lift on `BReg S` -/

section GlobalAngleLift

private theorem mul_star_mem_slitPlane_of_close {z w : ℂ}
    (hw : ‖w‖ = 1) (hlt : ‖z - w‖ < 1) :
    z * star w ∈ Complex.slitPlane := by
  have hdist : ‖z * star w - 1‖ < 1 := by
    have hmul : z * star w - 1 = (z - w) * star w := by
      have hw1 : w * star w = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hw]; simp
      calc z * star w - 1 = z * star w - w * star w := by rw [hw1]
        _ = (z - w) * star w := by ring
    rw [hmul, norm_mul, norm_star, hw, mul_one]
    exact hlt
  have hre_le : 1 - (z * star w).re ≤ ‖z * star w - 1‖ := by
    have h1 : 1 - (z * star w).re = (1 - z * star w).re := by simp
    calc 1 - (z * star w).re = (1 - z * star w).re := h1
      _ ≤ ‖1 - z * star w‖ := Complex.re_le_norm _
      _ = ‖z * star w - 1‖ := norm_sub_rev _ _
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (by linarith)

private theorem exp_arg_mul_star_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Complex.exp ((Complex.arg (z * star w) : ℂ) * Complex.I) * w = z := by
  have hnorm : ‖z * star w‖ = 1 := by rw [norm_mul, norm_star, hz, hw, mul_one]
  have hdecomp := Complex.norm_mul_exp_arg_mul_I (z * star w)
  rw [hnorm, Complex.ofReal_one, one_mul] at hdecomp
  rw [hdecomp, mul_assoc]
  have hww : star w * w = 1 := by rw [Complex.star_def, Complex.conj_mul', hw]; simp
  rw [hww, mul_one]

private theorem path_trans_angle_change {X : Type*} [TopologicalSpace X]
    {Ψ : X → ℂ} {a b c : X} (p₁ : Path a b) (p₂ : Path b c)
    {θ₁ θ₂ θ₁₂ : unitInterval → ℝ}
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂) (hθ₁₂ : Continuous θ₁₂)
    (hl₁ : ∀ t, Ψ (p₁ t) = Complex.exp ((θ₁ t : ℂ) * Complex.I))
    (hl₂ : ∀ t, Ψ (p₂ t) = Complex.exp ((θ₂ t : ℂ) * Complex.I))
    (hl₁₂ : ∀ t, Ψ ((p₁.trans p₂) t) = Complex.exp ((θ₁₂ t : ℂ) * Complex.I)) :
    θ₁₂ 1 - θ₁₂ 0 = (θ₁ 1 - θ₁ 0) + (θ₂ 1 - θ₂ 0) := by
  let s₁ : unitInterval → unitInterval := fun t =>
    ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  let s₂ : unitInterval → unitInterval := fun t =>
    ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  have hs₁_cont : Continuous s₁ := (continuous_subtype_val.div_const 2).subtype_mk _
  have hs₂_cont : Continuous s₂ :=
    (continuous_const.add (continuous_subtype_val.div_const 2)).subtype_mk _
  have hp₁ : ∀ t : unitInterval, (p₁.trans p₂) (s₁ t) = p₁ t := fun t => by
    rw [Path.trans_apply]
    have hle : (s₁ t : ℝ) ≤ 1 / 2 := by change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2]
    rw [dite_eq_left hle]
    congr 1; ext; change 2 * ((t : ℝ) / 2) = (t : ℝ); ring
  have hp₂ : ∀ t : unitInterval, (p₁.trans p₂) (s₂ t) = p₂ t := fun t => by
    rw [Path.trans_apply]
    split_ifs with hle
    · have ht0 : t = 0 := by
        ext; simp only [Set.Icc.coe_zero]
        have : 1 / 2 + (t : ℝ) / 2 ≤ 1 / 2 := hle; linarith [t.2.1]
      have h1 : (⟨2 * (s₂ t : ℝ), by
          constructor <;> [linarith [(s₂ t).2.1]; linarith]⟩ : unitInterval) = 1 := by
        ext; change 2 * (1 / 2 + (t : ℝ) / 2) = 1; rw [ht0]; norm_num
      rw [h1, ht0, p₁.target, p₂.source]
    · congr 1; ext; change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring
  have hd₁ : θ₁₂ (s₁ 1) - θ₁₂ (s₁ 0) = θ₁ 1 - θ₁ 0 :=
    angle_lift_change_eq (hθ₁₂.comp hs₁_cont) hθ₁ fun t => by
      dsimp only [Function.comp_apply]
      rw [← hl₁₂ (s₁ t), hp₁ t, hl₁ t]
  have hd₂ : θ₁₂ (s₂ 1) - θ₁₂ (s₂ 0) = θ₂ 1 - θ₂ 0 :=
    angle_lift_change_eq (hθ₁₂.comp hs₂_cont) hθ₂ fun t => by
      dsimp only [Function.comp_apply]
      rw [← hl₁₂ (s₂ t), hp₂ t, hl₂ t]
  have h0 : s₁ 0 = 0 := by ext; norm_num [s₁]
  have hmid : s₁ 1 = s₂ 0 := by ext; norm_num [s₁, s₂]
  have h1 : s₂ 1 = 1 := by ext; norm_num [s₂]
  rw [h0] at hd₁
  rw [← hmid, h1] at hd₂
  linarith

private theorem path_symm_angle_change {X : Type*} [TopologicalSpace X]
    {Ψ : X → ℂ} {a b : X} (p : Path a b)
    {θ θ' : unitInterval → ℝ}
    (hθ : Continuous θ) (hθ' : Continuous θ')
    (hl : ∀ t, Ψ (p t) = Complex.exp ((θ t : ℂ) * Complex.I))
    (hl' : ∀ t, Ψ (p.symm t) = Complex.exp ((θ' t : ℂ) * Complex.I)) :
    θ' 1 - θ' 0 = -(θ 1 - θ 0) := by
  have h := angle_lift_change_eq hθ' (hθ.comp unitInterval.continuous_symm) fun t => by
    dsimp only [Function.comp_apply]
    rw [← hl' t, Path.symm_apply]
    exact hl (unitInterval.symm t)
  simp only [Function.comp_apply, unitInterval.symm_one, unitInterval.symm_zero] at h
  linarith

/-- Every continuous `S¹`-valued map `Ψ : BReg S → ℂ` admits a global continuous real angle lift
`Θ : BReg S → ℝ` (`Ψ b = exp (Θ b * I)`), using `SimplyConnectedSpace (BReg S)`. -/
theorem exists_angle_lift_BReg (S : SmoothVacuumBlackHoleExterior) {Ψ : BReg S → ℂ}
    (hΨ_cont : Continuous Ψ) (hΨ_norm : ∀ b, ‖Ψ b‖ = 1) :
    ∃ Θ : BReg S → ℝ, Continuous Θ ∧
      ∀ b : BReg S, Ψ b = Complex.exp ((Θ b : ℂ) * Complex.I) := by
  classical
  have : Nonempty (BReg S) := (instConnectedBReg S).toNonempty
  let b₀ : BReg S := Classical.arbitrary (BReg S)
  let p : ∀ b : BReg S, Path b₀ b := fun b => PathConnectedSpace.somePath b₀ b
  let liftOf : ∀ b : BReg S,
      { θ : unitInterval → ℝ // Continuous θ ∧ ∀ t, Ψ (p b t) = Complex.exp ((θ t : ℂ) * Complex.I) } :=
    fun b =>
      let hex := exists_unitInterval_angle_lift (hΨ_cont.comp (p b).continuous) (fun t => hΨ_norm (p b t))
      ⟨hex.choose, hex.choose_spec⟩
  let Θ : BReg S → ℝ := fun b =>
    Complex.arg (Ψ b₀) + ((liftOf b).1 1 - (liftOf b).1 0)
  have hΘ_lift : ∀ b : BReg S, Ψ b = Complex.exp ((Θ b : ℂ) * Complex.I) := fun b => by
    dsimp only [Θ]
    have h0 := (liftOf b).2.2 0
    have h1 := (liftOf b).2.2 1
    rw [(p b).source] at h0
    rw [(p b).target] at h1
    have harg := Complex.norm_mul_exp_arg_mul_I (Ψ b₀)
    rw [hΨ_norm b₀, Complex.ofReal_one, one_mul] at harg
    have hne : Complex.exp (((liftOf b).1 0 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hexp : Complex.exp (((Complex.arg (Ψ b₀) + ((liftOf b).1 1 - (liftOf b).1 0) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (Ψ b₀) : ℂ) * Complex.I) *
          (Complex.exp (((liftOf b).1 1 : ℂ) * Complex.I) /
            Complex.exp (((liftOf b).1 0 : ℂ) * Complex.I)) := by
      rw [← Complex.exp_sub, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp, harg, ← h1, ← h0]
    have hb0_ne : Ψ b₀ ≠ 0 := by
      intro h; have := hΨ_norm b₀; rw [h, norm_zero] at this; norm_num at this
    field_simp [hb0_ne]
  have hΘ_path : ∀ {b₁ b₂ : BReg S} (γ : Path b₁ b₂) (α : unitInterval → ℝ),
      Continuous α → (∀ t, Ψ (γ t) = Complex.exp ((α t : ℂ) * Complex.I)) →
      α 1 - α 0 = Θ b₂ - Θ b₁ := by
    intro b₁ b₂ γ α hα_cont hα_lift
    let q : Path b₀ b₂ := (p b₁).trans γ
    let L : Path b₀ b₀ := q.trans (p b₂).symm
    have hnull : Path.Homotopic L (Path.refl b₀) :=
      SimplyConnectedSpace.paths_homotopic L (Path.refl b₀)
    obtain ⟨θq, hθq_c, hθq_l⟩ :=
      exists_unitInterval_angle_lift (hΨ_cont.comp q.continuous) (fun t => hΨ_norm (q t))
    obtain ⟨θs, hθs_c, hθs_l⟩ :=
      exists_unitInterval_angle_lift (hΨ_cont.comp (p b₂).symm.continuous)
        (fun t => hΨ_norm ((p b₂).symm t))
    obtain ⟨θL, hθL_c, hθL_l⟩ :=
      exists_unitInterval_angle_lift (hΨ_cont.comp L.continuous) (fun t => hΨ_norm (L t))
    have hL0 : θL 1 = θL 0 :=
      s1_winding_zero_of_nullhomotopic Ψ hΨ_cont hΨ_norm hnull θL hθL_c hθL_l
    have hq_chg := path_trans_angle_change (p b₁) γ (liftOf b₁).2.1 hα_cont hθq_c
      (liftOf b₁).2.2 hα_lift hθq_l
    have hs_chg := path_symm_angle_change (p b₂) (liftOf b₂).2.1 hθs_c (liftOf b₂).2.2 hθs_l
    have hL_chg := path_trans_angle_change q (p b₂).symm hθq_c hθs_c hθL_c hθq_l hθs_l hθL_l
    dsimp only [Θ]
    linarith
  have hΘ_cont : Continuous Θ := by
    rw [continuous_iff_continuousAt]
    intro b
    obtain ⟨q₀, hq₀_reg, hq₀_eq⟩ := b.2
    obtain ⟨C⟩ := regularSliceChart_exists S hq₀_reg
    let φ := C.regChart
    have hb_src : b ∈ φ.source := by
      have : b = ⟨qInt S q₀, hq₀_eq ▸ b.2⟩ := Subtype.ext hq₀_eq.symm
      rw [this]; exact C.regChart_center_mem _
    have hφb : φ b = (0, 0) := by
      have hm1 : C.m = 1 := regularSliceChart_m_eq_one C
      change (C.freeChart hm1) b.1 = (0, 0)
      rw [← hq₀_eq]; exact C.freeChart_center hm1
    have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ φ.target := hφb ▸ φ.map_source hb_src
    have hΨφ_cont : ContinuousAt (fun w : Plane => Ψ (φ.symm w)) (0, 0) :=
      hΨ_cont.continuousAt.comp (φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds h0_tgt))
    have hΨφ_0 : Ψ (φ.symm (0, 0)) = Ψ b := by rw [← hφb, φ.left_inv hb_src]
    have hclose_nhds : {w : Plane | w ∈ φ.target ∧ ‖Ψ (φ.symm w) - Ψ b‖ < 1} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      refine Filter.inter_mem (φ.open_target.mem_nhds h0_tgt) ?_
      have hsub : ContinuousAt (fun w : Plane => ‖Ψ (φ.symm w) - Ψ b‖) (0, 0) :=
        (hΨφ_cont.sub continuousAt_const).norm
      exact hsub.preimage_mem_nhds (Iio_mem_nhds (by rw [hΨφ_0, sub_self, norm_zero]; exact zero_lt_one))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hclose_nhds
    let V : Set (BReg S) := φ.source ∩ φ ⁻¹' Metric.ball ((0 : ℝ), (0 : ℝ)) r
    have hV_open : IsOpen V :=
      φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hb_V : b ∈ V := ⟨hb_src, by rw [Set.mem_preimage, hφb]; exact Metric.mem_ball_self hr_pos⟩
    have hΘ_loc : ∀ x ∈ V, Θ x = Θ b + Complex.arg (Ψ x * star (Ψ b)) := fun x hx => by
      have hφx_ball : φ x ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := hx.2
      have hray_ball : ∀ t : unitInterval, (t : ℝ) • φ x ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := fun t => by
        change dist (φ x) (0 : Plane) < r at hφx_ball
        change dist ((t : ℝ) • φ x) (0 : Plane) < r
        rw [dist_zero_right] at hφx_ball ⊢
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        calc (t : ℝ) * ‖φ x‖ ≤ 1 * ‖φ x‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
          _ = ‖φ x‖ := one_mul _
          _ < r := hφx_ball
      let γx : Path b x :=
        { toFun := fun t => φ.symm ((t : ℝ) • φ x)
          continuous_toFun :=
            φ.continuousOn_invFun.comp_continuous (continuous_subtype_val.smul continuous_const)
              fun t => (hr_sub (hray_ball t)).1
          source' := by
            simp only [Set.Icc.coe_zero, zero_smul]
            change φ.symm ((0 : ℝ), (0 : ℝ)) = b
            rw [← hφb, φ.left_inv hb_src]
          target' := by simp [φ.left_inv hx.1] }
      let αx : unitInterval → ℝ := fun t => Θ b + Complex.arg (Ψ (γx t) * star (Ψ b))
      have hαx_cont : Continuous αx := by
        rw [continuous_iff_continuousAt]
        intro t
        have hslit : Ψ (γx t) * star (Ψ b) ∈ Complex.slitPlane :=
          mul_star_mem_slitPlane_of_close (hΨ_norm b) (hr_sub (hray_ball t)).2
        have hmul : ContinuousAt (fun s : unitInterval => Ψ (γx s) * star (Ψ b)) t :=
          (hΨ_cont.comp γx.continuous).continuousAt.mul continuousAt_const
        exact continuousAt_const.add
          ((Complex.continuousAt_arg hslit).comp (f := fun s : unitInterval => Ψ (γx s) * star (Ψ b)) hmul)
      have hαx_lift : ∀ t : unitInterval, Ψ (γx t) = Complex.exp ((αx t : ℂ) * Complex.I) := fun t => by
        dsimp only [αx]
        push_cast
        rw [add_mul, Complex.exp_add, mul_comm (Complex.exp ((Θ b : ℂ) * Complex.I)), ← hΘ_lift b]
        exact (exp_arg_mul_star_eq (hΨ_norm (γx t)) (hΨ_norm b)).symm
      have hchg := hΘ_path γx αx hαx_cont hαx_lift
      have hα0 : αx 0 = Θ b := by
        dsimp only [αx]; rw [γx.source]
        have hbb : Ψ b * star (Ψ b) = 1 := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', hΨ_norm b]; simp
        rw [hbb, Complex.arg_one, add_zero]
      have hα1 : αx 1 = Θ b + Complex.arg (Ψ x * star (Ψ b)) := by
        dsimp only [αx]; rw [γx.target]
      linarith
    have hloc_cont : ContinuousAt (fun x : BReg S => Θ b + Complex.arg (Ψ x * star (Ψ b))) b := by
      have hbb : Ψ b * star (Ψ b) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hΨ_norm b]; simp
      have hslit : Ψ b * star (Ψ b) ∈ Complex.slitPlane := by
        rw [hbb]; exact Complex.one_mem_slitPlane
      have hmul : ContinuousAt (fun x : BReg S => Ψ x * star (Ψ b)) b :=
        hΨ_cont.continuousAt.mul continuousAt_const
      exact continuousAt_const.add
        ((Complex.continuousAt_arg hslit).comp (f := fun x : BReg S => Ψ x * star (Ψ b)) hmul)
    exact hloc_cont.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hb_V,
      fun x hx => (hΘ_loc x hx).symm⟩)
  exact ⟨Θ, hΘ_cont, hΘ_lift⟩

end GlobalAngleLift

/-! ## Section 2: Horizon Collar Regularity Equivalence -/

section SliceCollarRegularity

private theorem mfderiv_axialFlow_lincomb (S : SmoothVacuumBlackHoleExterior)
    (c₁ c₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => S.axialFlow (c₁ * t) (c₂ * t) p) 0 (1 : ℝ) =
      c₁ • S.Φ₁ p + c₂ • S.Φ₂ p := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) ∞
      (fun q : ℝ × ℝ => S.axialFlow q.1 q.2 p) :=
    S.axial_smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))
  have hcur : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => (c₁ * t, c₂ * t)) :=
    (contDiff_const.mul contDiff_id).contMDiff.prodMk (contDiff_const.mul contDiff_id).contMDiff
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
    (hcur.mdifferentiable (by simp) 0) (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) =
      (c₁, c₂) := by
    have h1 : HasFDerivAt (fun t : ℝ => (c₁ * t, c₂ * t))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) 0 := by
      have ha : HasFDerivAt (fun t : ℝ => c₁ * t) (c₁ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₁
      have hb : HasFDerivAt (fun t : ℝ => c₂ * t) (c₂ • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id 0).const_mul c₂
      convert ha.prodMk hb using 1; ext <;> simp
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (c₁, c₂)) := by
      rw [← modelWithCornersSelf_prod]; exact h1.hasMFDerivAt
    rw [h2.mfderiv]; exact one_smul ℝ _
  have h10 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5)
      (fun q : ℝ × ℝ => S.axialFlow q.1 q.2 p) (0, 0) (1, 0) = S.Φ₁ p := by
    have hcur1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
      contMDiff_id.prodMk contMDiff_const
    have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur1.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0 (1 : ℝ) =
        (1, 0) := by
      have hfd : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
        (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
      have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      exact congrArg (fun M => M (1 : ℝ)) hmf.mfderiv
    rw [hv1] at hc1
    rw [S.Φ₁_gen]; exact hc1.symm
  have h01 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5)
      (fun q : ℝ × ℝ => S.axialFlow q.1 q.2 p) (0, 0) (0, 1) = S.Φ₂ p := by
    have hcur2 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ) (hsm.mdifferentiable (by simp) _)
      (hcur2.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv2 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0 (1 : ℝ) =
        (0, 1) := by
      have hfd : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
        (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
      have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) := by
        rw [← modelWithCornersSelf_prod]; exact hfd.hasMFDerivAt
      exact congrArg (fun M => M (1 : ℝ)) hmf.mfderiv
    rw [hv2] at hc2
    rw [S.Φ₂_gen]; exact hc2.symm
  have hdecomp : ((c₁, c₂) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))) =
      c₁ • ((1, 0) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))) +
      c₂ • ((0, 1) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))) := by
    ext <;> simp
  have h00 : (c₁ * (0 : ℝ), c₂ * (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by simp
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
    ((fun q : ℝ × ℝ => S.axialFlow q.1 q.2 p) ∘ fun t : ℝ => (c₁ * t, c₂ * t)) 0 1 = _
  rw [hcomp, hvel]
  have hcast : ∀ {a : ℝ × ℝ} (ha : a = (0, 0)),
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord5) (fun q : ℝ × ℝ => S.axialFlow q.1 q.2 p) a (c₁, c₂) =
        c₁ • S.Φ₁ p + c₂ • S.Φ₂ p := by
    rintro _ rfl
    rw [hdecomp, map_add, map_smul, map_smul, h10, h01]
  exact hcast h00

/-- Along the spacelike horizon collar `S.sliceCollar`, a linear combination of the ambient
axial Killing fields `S.Φ₁, S.Φ₂` vanishes at `S.sliceCollar.map (ρ, q)` if and only if the
same linear combination of `(ΦH₁, ΦH₂)` vanishes at `q ∈ S.H`. -/
theorem sliceCollar_lincomb_eq_zero_iff (S : SmoothVacuumBlackHoleExterior)
    (ρ : ℝ) (q : S.H) (c₁ c₂ : ℝ) :
    c₁ • S.Φ₁ (S.sliceCollar.map (horizonMk S ρ q)) +
      c₂ • S.Φ₂ (S.sliceCollar.map (horizonMk S ρ q)) = 0 ↔
    c₁ • ΦH₁ S q + c₂ • ΦH₂ S q = 0 := by
  let γ_H : ℝ → S.H := fun t => axialH S (c₁ * t) (c₂ * t) q
  let γ_cyl : ℝ → HorizonCylinder S.H := fun t => horizonMk S ρ (γ_H t)
  have hγH_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_H :=
    (axialH_smooth S).comp
      (((contDiff_const.mul contDiff_id).contMDiff.prodMk
        (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)
  have hγcyl_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ γ_cyl :=
    horizonCylinder_mk_contMDiff S contDiff_const hγH_sm
  have hcomp_eq : S.sliceCollar.map ∘ γ_cyl =
      fun t : ℝ => S.axialFlow (c₁ * t) (c₂ * t) (S.sliceCollar.map (horizonMk S ρ q)) := by
    funext t
    exact (S.sliceCollar_axial (c₁ * t) (c₂ * t) ρ q (γ_H t)
      (horizonEmb_axialH S (c₁ * t) (c₂ * t) q).symm).symm
  have hγcyl_0 : γ_cyl 0 = horizonMk S ρ q := by
    change (ρ, axialH S (c₁ * 0) (c₂ * 0) q) = (ρ, q)
    simp [axialH_zero]
  have hchain : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (γ_cyl 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ γ_cyl) 0 (1 : ℝ) :=
    (mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × Vec3)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
      (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _)
      (hγcyl_sm.mdifferentiable (by simp) 0) (1 : ℝ)).symm
  -- Compute `mfderiv γ_cyl 0 1` via `HasMFDerivAt.prodMk` on `ℝ × S.H`
  have hγcyl_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ) =
      ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0 (1 : ℝ)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => ρ) 0
        (0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) ρ) :=
      hasMFDerivAt_const ρ (0 : ℝ)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0) :=
      (hγH_sm.mdifferentiable (by simp) 0).hasMFDerivAt
    have hprod : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0
        ((0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) ρ).prod
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0)) := by
      rw [modelWithCornersSelf_prod]
      exact h1.prodMk h2
    exact congrArg (fun M => M (1 : ℝ)) hprod.mfderiv
  -- Note `mfderiv γ_H 0 1 = c₁ • ΦH₁ S q + c₂ • ΦH₂ S q` (transported along `γ_H 0 = q`)
  have hγH_d : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0 (1 : ℝ) : Vec3) =
      ((c₁ • ΦH₁ S q + c₂ • ΦH₂ S q : TangentSpace 𝓘(ℝ, Vec3) q) : Vec3) := by
    have h := mfderiv_axialH_lincomb S c₁ c₂ q
    exact congrArg (fun v : TangentSpace 𝓘(ℝ, Vec3) _ => (v : Vec3)) h
  have h_ambient : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ γ_cyl) 0 (1 : ℝ) : Coord5) =
      ((c₁ • S.Φ₁ (S.sliceCollar.map (horizonMk S ρ q)) +
        c₂ • S.Φ₂ (S.sliceCollar.map (horizonMk S ρ q)) :
          TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map (horizonMk S ρ q))) : Coord5) := by
    have h := mfderiv_axialFlow_lincomb S c₁ c₂ (S.sliceCollar.map (horizonMk S ρ q))
    rw [hcomp_eq]
    exact congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) _ => (v : Coord5)) h
  -- Injectivity of `mfderiv S.sliceCollar.map` by `S.sliceCollar.spacelike`
  have hinj_col : ∀ w : TangentSpace 𝓘(ℝ, ℝ × Vec3) (γ_cyl 0),
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (γ_cyl 0) w = 0 → w = 0 := by
    intro w hw; by_contra hne
    have hpos := S.sliceCollar.spacelike (γ_cyl 0) w hne
    change 0 < S.g.form (S.sliceCollar.map (γ_cyl 0))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (γ_cyl 0) w)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (γ_cyl 0) w) at hpos
    rw [hw, map_zero] at hpos
    simp at hpos
  constructor
  · intro h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ γ_cyl) 0 (1 : ℝ) = 0 := by
      rw [h_ambient, h0]
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ) = 0 :=
      hinj_col _ (hchain.trans h1)
    rw [hγcyl_d] at h2
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0 (1 : ℝ) : Vec3) = 0 := congrArg Prod.snd h2
    change ((c₁ • ΦH₁ S q + c₂ • ΦH₂ S q : TangentSpace 𝓘(ℝ, Vec3) q) : Vec3) = 0
    rw [← hγH_d, h3]
  · intro h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ) = 0 := by
      rw [hγcyl_d]
      change ((0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) γ_H 0 (1 : ℝ) : Vec3)) = (0, 0)
      rw [hγH_d, h0]
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ γ_cyl) 0 (1 : ℝ) = 0 := by
      rw [← hchain, h1, map_zero]
    change ((c₁ • S.Φ₁ (S.sliceCollar.map (horizonMk S ρ q)) +
      c₂ • S.Φ₂ (S.sliceCollar.map (horizonMk S ρ q)) :
        TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map (horizonMk S ρ q))) : Coord5) = 0
    rw [← h_ambient, h2]

/-- For `ρ > 0`, a collar point `S.sliceCollar.map (ρ, q)` lies in `regularExterior S` if and
only if `q ∈ S.H` is a regular horizon point (`IsRegularH S q`). -/
theorem sliceCollar_mem_regularExterior_iff (S : SmoothVacuumBlackHoleExterior)
    {ρ : ℝ} (hρ : 0 < ρ) (q : S.H) :
    S.sliceCollar.map (horizonMk S ρ q) ∈ regularExterior S ↔ IsRegularH S q := by
  constructor
  · intro hreg c hc
    exact hreg.2 c ((sliceCollar_lincomb_eq_zero_iff S ρ q (c 0) (c 1)).mpr hc)
  · intro hreg
    refine ⟨S.sliceCollar_pos_mem_exterior ρ q hρ, fun c hc => ?_⟩
    exact hreg c ((sliceCollar_lincomb_eq_zero_iff S ρ q (c 0) (c 1)).mp hc)

end SliceCollarRegularity

/-! ## Section 3: Local Connectedness of `BReg` Inside `BAll` -/

section LocalBRegConnected

/-- The regular interior locus inside the full orbit space `BAll S`. -/
def BAllRegSet (S : SmoothVacuumBlackHoleExterior) : Set (BAll S) :=
  inclIntToAll S '' BRegSet S

/-- The boundary locus (axes + corners + horizon) inside the full orbit space `BAll S`. -/
def BAllBdySet (S : SmoothVacuumBlackHoleExterior) : Set (BAll S) :=
  (BAllRegSet S)ᶜ

theorem qAll_mem_BAllRegSet_iff (S : SmoothVacuumBlackHoleExterior) (p : S.slice) :
    qAll S p ∈ BAllRegSet S ↔ p.1 ∈ regularExterior S := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
    rw [inclIntToAll_qInt] at heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
    have hp : p.1 = S.axialFlow θ₁ θ₂ (S.sliceMarking.map q) := (congrArg Subtype.val hact).symm
    rw [hp]
    exact axialFlow_mem_regularExterior S θ₁ θ₂ hq
  · intro hreg
    have hmem : p.1 ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]; exact ⟨p.2, hreg.1⟩
    obtain ⟨q, hq⟩ := hmem
    refine ⟨qInt S q, ⟨q, ?_, rfl⟩, ?_⟩
    · change S.sliceMarking.map q ∈ regularExterior S; rwa [hq]
    · rw [inclIntToAll_qInt]; exact congrArg (qAll S) (Subtype.ext hq)

theorem isOpen_BAllRegSet (S : SmoothVacuumBlackHoleExterior) : IsOpen (BAllRegSet S) :=
  (inclIntToAll_isOpenEmbedding S).isOpenMap _ (isOpen_BRegSet S)

theorem isClosed_BAllBdySet (S : SmoothVacuumBlackHoleExterior) : IsClosed (BAllBdySet S) :=
  (isOpen_BAllRegSet S).isClosed_compl

/-- Every point `y : BAll S` has arbitrarily small open neighborhoods `W ⊆ BAll S` whose
intersection with the regular interior `BAllRegSet S` is connected (and nonempty). -/
theorem local_BReg_connected_BAll (S : SmoothVacuumBlackHoleExterior)
    (y : BAll S) {U : Set (BAll S)} (hU : IsOpen U) (hy : y ∈ U) :
    ∃ W : Set (BAll S), IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      IsConnected (W ∩ BAllRegSet S) := by
  by_cases hmem_int : y ∈ Set.range (inclIntToAll S)
  · -- Case A: interior slice point `y = inclIntToAll S (qInt S q₀)`
    obtain ⟨b, rfl⟩ := hmem_int
    obtain ⟨q₀, rfl⟩ := (sliceIntAction S).proj_surj b
    let U_int : Set (BInt S) := inclIntToAll S ⁻¹' U
    have hUint_o : IsOpen U_int := hU.preimage (inclIntToAll_isOpenEmbedding S).continuous
    have hq0_Uint : qInt S q₀ ∈ U_int := hy
    by_cases hreg : S.sliceMarking.map q₀ ∈ regularExterior S
    · -- Subcase A1: regular interior point
      obtain ⟨C⟩ := regularSliceChart_exists S hreg
      have hm1 : C.m = 1 := regularSliceChart_m_eq_one C
      let φ := C.freeChart hm1
      have h0_src : qInt S q₀ ∈ φ.source := C.center_mem_quotTube
      have hφ0 : φ (qInt S q₀) = (0, 0) := C.freeChart_center hm1
      have hpre_o : IsOpen (φ.target ∩ φ.symm ⁻¹' U_int) :=
        φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hUint_o
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ φ.target ∩ φ.symm ⁻¹' U_int :=
        ⟨hφ0 ▸ φ.map_source h0_src, by change φ.symm (0, 0) ∈ U_int; rw [← hφ0, φ.left_inv h0_src]; exact hq0_Uint⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_o _ h0_mem
      let B_r : Set Plane := Metric.ball ((0 : ℝ), (0 : ℝ)) r
      let W_int : Set (BInt S) := φ.source ∩ φ ⁻¹' B_r
      have hWint_o : IsOpen W_int :=
        φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      let W : Set (BAll S) := inclIntToAll S '' W_int
      have hW_o : IsOpen W := (inclIntToAll_isOpenEmbedding S).isOpenMap _ hWint_o
      have hy_W : inclIntToAll S (qInt S q₀) ∈ W :=
        ⟨qInt S q₀, ⟨h0_src, by rw [Set.mem_preimage, hφ0]; exact Metric.mem_ball_self hr_pos⟩, rfl⟩
      have hW_sub_U : W ⊆ U := by
        rintro _ ⟨x, ⟨hx_s, hx_b⟩, rfl⟩
        have hx_eq : φ.symm (φ x) = x := φ.left_inv hx_s
        have := (hr_sub hx_b).2
        rwa [Set.mem_preimage, hx_eq] at this
      have hW_sub_reg : W ⊆ BAllRegSet S := by
        rintro _ ⟨x, ⟨hx_s, _⟩, rfl⟩
        exact ⟨x, C.quotTube_subset_BRegSet hx_s, rfl⟩
      have hW_eq_img : W = (inclIntToAll S ∘ φ.symm) '' B_r := by
        ext z; constructor
        · rintro ⟨x, ⟨hx_s, hx_b⟩, rfl⟩
          exact ⟨φ x, hx_b, by simp [φ.left_inv hx_s]⟩
        · rintro ⟨w, hw, rfl⟩
          have hw_t : w ∈ φ.target := (hr_sub hw).1
          exact ⟨φ.symm w, ⟨φ.map_target hw_t, by rw [Set.mem_preimage, φ.right_inv hw_t]; exact hw⟩, rfl⟩
      have hW_conn : IsConnected (W ∩ BAllRegSet S) := by
        rw [Set.inter_eq_left.mpr hW_sub_reg, hW_eq_img]
        exact (convex_ball ((0 : ℝ), (0 : ℝ)) r).isConnected (Metric.nonempty_ball.mpr hr_pos)
          |>.image _ ((inclIntToAll_isOpenEmbedding S).continuous.comp_continuousOn
            (φ.continuousOn_invFun.mono fun w hw => (hr_sub hw).1))
      exact ⟨W, hW_o, hy_W, hW_sub_U, hW_conn⟩
    · by_cases hcor : S.sliceMarking.map q₀ ∈ axisCorners S
      · -- Subcase A3: axis-axis corner
        obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
        let e := C.quotHomeo
        have h0_mem : qInt S q₀ ∈ C.quotTube := C.center_mem_quotTube
        let U_sub : Set (QuadDisk C.r_euc) := e.symm ⁻¹' (Subtype.val ⁻¹' U_int)
        have hUsub_o : IsOpen U_sub :=
          (hUint_o.preimage continuous_subtype_val).preimage e.symm.continuous
        let p0 : QuadDisk C.r_euc := ⟨(0, 0), ⟨le_rfl, le_rfl, by simp [sq_pos_of_pos C.r_euc_pos]⟩⟩
        have hp0_mem : p0 ∈ U_sub := by
          have hsym : e.symm p0 = ⟨qInt S q₀, h0_mem⟩ := by
            apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext C.quotHomeo_center.symm
          change (e.symm p0).1 ∈ U_int; rw [hsym]; exact hq0_Uint
        obtain ⟨V_pl, hVpl_o, hVpl_eq⟩ := isOpen_induced_iff.mp hUsub_o
        have h0_Vpl : ((0 : ℝ), (0 : ℝ)) ∈ V_pl := by
          have : p0 ∈ Subtype.val ⁻¹' V_pl := hVpl_eq ▸ hp0_mem
          exact this
        obtain ⟨r₀, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hVpl_o _ h0_Vpl
        let r : ℝ := min (r₀ / 2) (C.r_euc / 2)
        have hr_pos : 0 < r := lt_min (half_pos hr0_pos) (half_pos C.r_euc_pos)
        let Box_pl : Set Plane := {p : Plane | p.1 < r ∧ p.2 < r}
        have hBox_o : IsOpen Box_pl :=
          (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
        let Q_box : Set (QuadDisk C.r_euc) := Subtype.val ⁻¹' Box_pl
        have hQbox_o : IsOpen Q_box := hBox_o.preimage continuous_subtype_val
        have hQbox_sub : Q_box ⊆ U_sub := by
          intro p hp
          rw [← hVpl_eq]; apply hr0_sub
          change dist p.1 (0 : Plane) < r₀
          rw [dist_zero_right, Prod.norm_def]
          have hr_le : r ≤ r₀ / 2 := min_le_left _ _
          have h1 : ‖p.1.1‖ < r₀ := by rw [Real.norm_of_nonneg p.2.1]; linarith [hp.1]
          have h2 : ‖p.1.2‖ < r₀ := by rw [Real.norm_of_nonneg p.2.2.1]; linarith [hp.2]
          exact max_lt h1 h2
        let W_int : Set (BInt S) := Subtype.val '' (e.symm '' Q_box)
        have hWint_o : IsOpen W_int :=
          C.isOpen_quotTube.isOpenMap_subtype_val _ (e.symm.isOpenMap _ hQbox_o)
        let W : Set (BAll S) := inclIntToAll S '' W_int
        have hW_o : IsOpen W := (inclIntToAll_isOpenEmbedding S).isOpenMap _ hWint_o
        have hy_W : inclIntToAll S (qInt S q₀) ∈ W := by
          refine ⟨qInt S q₀, ⟨⟨qInt S q₀, h0_mem⟩, ⟨p0, ⟨hr_pos, hr_pos⟩, ?_⟩, rfl⟩, rfl⟩
          apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext C.quotHomeo_center.symm
        have hW_sub_U : W ⊆ U := by
          rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
          exact hQbox_sub hp
        -- Identify `W ∩ BAllRegSet S` with image of `(0, r) × (0, r)`
        have hIoo_in_Q : ∀ p : Plane, p ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (0 : ℝ) r → p ∈ QuadDisk C.r_euc := by
          rintro p ⟨hp1, hp2⟩
          refine ⟨hp1.1.le, hp2.1.le, ?_⟩
          have hr_le : r ≤ C.r_euc / 2 := min_le_right _ _
          nlinarith [hp1.1, hp1.2, hp2.1, hp2.2, C.r_euc_pos]
        let Φq : Plane → BAll S := fun p => inclIntToAll S (qInt S (C.sliceMap ![p.1, 0, p.2, 0]))
        have hWreg_eq : W ∩ BAllRegSet S = Φq '' (Set.Ioo 0 r ×ˢ Set.Ioo 0 r) := by
          ext z; constructor
          · rintro ⟨⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, ⟨x, hx_reg, hxe⟩⟩
            have hxeq : x = (e.symm p).1 := (inclIntToAll_isOpenEmbedding S).injective hxe
            rw [hxeq] at hx_reg
            have hpos := (C.quotHomeo_mem_BRegSet_iff (e.symm p)).mp hx_reg
            rw [e.apply_symm_apply] at hpos
            exact ⟨p.1, ⟨⟨hpos.1, hp.1⟩, ⟨hpos.2, hp.2⟩⟩, rfl⟩
          · rintro ⟨p, hp, rfl⟩
            have hpQ : p ∈ QuadDisk C.r_euc := hIoo_in_Q p hp
            let p' : QuadDisk C.r_euc := ⟨p, hpQ⟩
            refine ⟨⟨(e.symm p').1, ⟨e.symm p', ⟨p', ⟨hp.1.2, hp.2.2⟩, rfl⟩, rfl⟩, rfl⟩,
              ⟨(e.symm p').1, ?_, rfl⟩⟩
            rw [C.quotHomeo_mem_BRegSet_iff, e.apply_symm_apply]
            exact ⟨hp.1.1, hp.2.1⟩
        have hΦq_cont : ContinuousOn Φq (Set.Ioo 0 r ×ˢ Set.Ioo 0 r) := by
          have hmap : Continuous (fun p : Plane => (![p.1, 0, p.2, 0] : Coord4)) := by
            rw [continuous_pi_iff]; intro i; fin_cases i
            · exact continuous_fst
            · exact continuous_const
            · exact continuous_snd
            · exact continuous_const
          exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn
            (C.sliceMap_smooth.continuousOn.comp hmap.continuousOn fun p hp => by
              change ∑ i : Fin 4, (![p.1, 0, p.2, 0] : Coord4) i ^ 2 < C.r_euc ^ 2
              simpa [Fin.sum_univ_four] using (hIoo_in_Q p hp).2.2)
        have hW_conn : IsConnected (W ∩ BAllRegSet S) := by
          rw [hWreg_eq]
          exact ((isConnected_Ioo hr_pos).prod (isConnected_Ioo hr_pos)).image Φq hΦq_cont
        exact ⟨W, hW_o, hy_W, hW_sub_U, hW_conn⟩
      · -- Subcase A2: open axis point
        obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hreg hcor
        let e := C.quotHomeo
        have h0_mem : qInt S q₀ ∈ C.quotTube := C.center_mem_quotTube
        let U_sub : Set (HalfDisk C.δ) := e.symm ⁻¹' (Subtype.val ⁻¹' U_int)
        have hUsub_o : IsOpen U_sub :=
          (hUint_o.preimage continuous_subtype_val).preimage e.symm.continuous
        let p0 : HalfDisk C.δ := ⟨(0, 0), ⟨le_rfl, C.δ_pos, by simp [C.δ_pos]⟩⟩
        have hp0_mem : p0 ∈ U_sub := by
          have hsym : e.symm p0 = ⟨qInt S q₀, h0_mem⟩ := by
            apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext C.quotHomeo_center.symm
          change (e.symm p0).1 ∈ U_int; rw [hsym]; exact hq0_Uint
        obtain ⟨V_pl, hVpl_o, hVpl_eq⟩ := isOpen_induced_iff.mp hUsub_o
        have h0_Vpl : ((0 : ℝ), (0 : ℝ)) ∈ V_pl := by
          have : p0 ∈ Subtype.val ⁻¹' V_pl := hVpl_eq ▸ hp0_mem
          exact this
        obtain ⟨r₀, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hVpl_o _ h0_Vpl
        let r : ℝ := min (r₀ / 2) (C.δ / 2)
        have hr_pos : 0 < r := lt_min (half_pos hr0_pos) (half_pos C.δ_pos)
        let Box_pl : Set Plane := {p : Plane | p.1 < r ∧ |p.2| < r}
        have hBox_o : IsOpen Box_pl :=
          (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
        let H_box : Set (HalfDisk C.δ) := Subtype.val ⁻¹' Box_pl
        have hHbox_o : IsOpen H_box := hBox_o.preimage continuous_subtype_val
        have hHbox_sub : H_box ⊆ U_sub := by
          intro p hp
          rw [← hVpl_eq]; apply hr0_sub
          change dist p.1 (0 : Plane) < r₀
          rw [dist_zero_right, Prod.norm_def]
          have hr_le : r ≤ r₀ / 2 := min_le_left _ _
          have h1 : ‖p.1.1‖ < r₀ := by rw [Real.norm_of_nonneg p.2.1]; linarith [hp.1]
          have h2 : ‖p.1.2‖ < r₀ := by rw [Real.norm_eq_abs]; linarith [hp.2]
          exact max_lt h1 h2
        let W_int : Set (BInt S) := Subtype.val '' (e.symm '' H_box)
        have hWint_o : IsOpen W_int :=
          C.isOpen_quotTube.isOpenMap_subtype_val _ (e.symm.isOpenMap _ hHbox_o)
        let W : Set (BAll S) := inclIntToAll S '' W_int
        have hW_o : IsOpen W := (inclIntToAll_isOpenEmbedding S).isOpenMap _ hWint_o
        have hy_W : inclIntToAll S (qInt S q₀) ∈ W := by
          refine ⟨qInt S q₀, ⟨⟨qInt S q₀, h0_mem⟩, ⟨p0, ⟨hr_pos, by change |(0 : ℝ)| < r; simpa using hr_pos⟩, ?_⟩, rfl⟩, rfl⟩
          apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext C.quotHomeo_center.symm
        have hW_sub_U : W ⊆ U := by
          rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
          exact hHbox_sub hp
        have hIoo_in_H : ∀ p : Plane, p ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-r) r → p ∈ HalfDisk C.δ := by
          rintro p ⟨hp1, hp2⟩
          have hr_le : r ≤ C.δ / 2 := min_le_right _ _
          exact ⟨hp1.1.le, by linarith [hp1.2, C.δ_pos],
            by rw [abs_lt]; exact ⟨by linarith [hp2.1, C.δ_pos], by linarith [hp2.2, C.δ_pos]⟩⟩
        let Φa : Plane → BAll S := fun p => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))
        have hWreg_eq : W ∩ BAllRegSet S = Φa '' (Set.Ioo 0 r ×ˢ Set.Ioo (-r) r) := by
          ext z; constructor
          · rintro ⟨⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, ⟨x, hx_reg, hxe⟩⟩
            have hxeq : x = (e.symm p).1 := (inclIntToAll_isOpenEmbedding S).injective hxe
            rw [hxeq] at hx_reg
            have hpos := (C.quotHomeo_mem_BRegSet_iff (e.symm p)).mp hx_reg
            rw [e.apply_symm_apply] at hpos
            exact ⟨p.1, ⟨⟨hpos, hp.1⟩, abs_lt.mp hp.2⟩, rfl⟩
          · rintro ⟨p, hp, rfl⟩
            have hpH : p ∈ HalfDisk C.δ := hIoo_in_H p hp
            let p' : HalfDisk C.δ := ⟨p, hpH⟩
            refine ⟨⟨(e.symm p').1, ⟨e.symm p', ⟨p', ⟨hp.1.2, abs_lt.mpr hp.2⟩, rfl⟩, rfl⟩, rfl⟩,
              ⟨(e.symm p').1, ?_, rfl⟩⟩
            rw [C.quotHomeo_mem_BRegSet_iff, e.apply_symm_apply]
            exact hp.1.1
        have hΦa_cont : ContinuousOn Φa (Set.Ioo 0 r ×ˢ Set.Ioo (-r) r) := by
          have hmap : Continuous (fun p : Plane => (p.1, (0 : ℝ), p.2)) :=
            continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
          exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn
            (C.sliceMap_smooth.continuousOn.comp hmap.continuousOn fun p hp => by
              have hH := hIoo_in_H p hp
              exact ⟨by simp [sq_lt_sq₀ hH.1 C.δ_pos.le, hH.2.1], hH.2.2⟩)
        have hW_conn : IsConnected (W ∩ BAllRegSet S) := by
          rw [hWreg_eq]
          exact ((isConnected_Ioo hr_pos).prod (isConnected_Ioo (by linarith))).image Φa hΦa_cont
        exact ⟨W, hW_o, hy_W, hW_sub_U, hW_conn⟩
  · -- Case B: horizon point `y = qAll S ⟨S.horizonEmb q₀, _⟩`
    have hy_hor : y ∈ qAll S '' {p : S.slice | p.1 ∈ Set.range S.horizonEmb} := by
      rw [← range_inclIntToAll_compl]; exact hmem_int
    rcases hy_hor with ⟨p₀, ⟨q₀, hq₀_eq⟩, rfl⟩
    obtain ⟨vL, vR, hvL_prim, hvR_prim, ⟨hm⟩⟩ := exists_horizonMeridianRaw S
    obtain ⟨U_col, hUcol_open, hH_sub_Ucol, hUcol_sub_range⟩ := S.sliceCollar_nhds
    let s₀ : ℝ := hm.s q₀
    have hs0_mem : s₀ ∈ Set.Icc 0 hm.L_H := hm.s_mem q₀
    -- Tube lemma on `{0} × S.H ⊆ S.sliceCollar.map ⁻¹' U_col` → `r_col > 0`
    have hpre_Ucol_o : IsOpen (S.sliceCollar.map ⁻¹' U_col) :=
      hUcol_open.preimage S.sliceCollar.embedded.contMDiff.continuous
    have hex_rcol : ∃ r_col : ℝ, 0 < r_col ∧
        ∀ ρ : ℝ, |ρ| < r_col → ∀ q : S.H, S.sliceCollar.map (horizonMk S ρ q) ∈ U_col := by
      have h0_in : ∀ q : S.H, horizonMk S 0 q ∈ S.sliceCollar.map ⁻¹' U_col := fun q => by
        change S.sliceCollar.map (0, q) ∈ U_col
        rw [S.sliceCollar_zero]; exact hH_sub_Ucol ⟨q, rfl⟩
      have hbox : ∀ q : S.H, ∃ (ε : ℝ) (V : Set S.H),
          0 < ε ∧ IsOpen V ∧ q ∈ V ∧
          Set.Ioo (-ε) ε ×ˢ V ⊆ S.sliceCollar.map ⁻¹' U_col := fun q => by
        have hnhds : S.sliceCollar.map ⁻¹' U_col ∈ 𝓝 ((0 : ℝ), q) := hpre_Ucol_o.mem_nhds (h0_in q)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        rcases hnhds with ⟨A, hA, B, hB, hAB⟩
        obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.mp hA
        obtain ⟨V, hVB, hVo, hqV⟩ := mem_nhds_iff.mp hB
        refine ⟨ε, V, hε, hVo, hqV, fun x hx => hAB ⟨hεA ?_, hVB hx.2⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hx.1
      choose ε V hε hVo hqV hsub using hbox
      obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo (fun q _ => Set.mem_iUnion.mpr ⟨q, hqV q⟩)
      have hF_ne : F.Nonempty := by
        obtain ⟨q_any⟩ := S.connH.toNonempty
        rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ q_any)) with ⟨q', hq'F, _⟩
        exact ⟨q', hq'F⟩
      let r_col : ℝ := F.inf' hF_ne ε
      have hr_pos : 0 < r_col := (Finset.lt_inf'_iff hF_ne).mpr fun q _ => hε q
      refine ⟨r_col, hr_pos, fun ρ hρ q => ?_⟩
      rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ q)) with ⟨q', hq'F, hqV'⟩
      have hle : r_col ≤ ε q' := Finset.inf'_le ε hq'F
      exact hsub q' ⟨abs_lt.mp (lt_of_lt_of_le hρ hle), hqV'⟩
    obtain ⟨r_col, hrcol_pos, hrcol⟩ := hex_rcol
    -- Continuous collar-meridian projection `Φ_col : ℝ × ℝ → BAll S`
    let clampS : ℝ → ℝ := fun t => max 0 (min hm.L_H t)
    have hclamp_cont : Continuous clampS := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t : ℝ, clampS t ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε) := fun t => by
      dsimp only [clampS]
      refine ⟨by linarith [le_max_left (0 : ℝ) (min hm.L_H t), hm.ε_pos], ?_⟩
      have h1 : min hm.L_H t ≤ hm.L_H := min_le_left _ _
      have h2 : max (0 : ℝ) (min hm.L_H t) ≤ hm.L_H := max_le hm.L_H_pos.le h1
      linarith [hm.ε_pos]
    let Φ_col : ℝ × ℝ → BAll S := fun w =>
      qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 w.1) (hm.γ (clampS w.2))),
        (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left 0 w.1)⟩
    have hΦcol_cont : Continuous Φ_col := by
      refine (sliceAllAction S).continuous_proj.comp (Continuous.subtype_mk ?_ _)
      have hγ_cont : Continuous (fun w : ℝ × ℝ => hm.γ (clampS w.2)) :=
        hm.γ_smooth.continuousOn.comp_continuous (hclamp_cont.comp continuous_snd) fun w => hclamp_mem w.2
      exact S.sliceCollar.embedded.contMDiff.continuous.comp
        ((continuous_const.max continuous_fst).prodMk hγ_cont)
    have hΦcol_eq_of_s : ∀ (ρ : ℝ) (hρ : 0 ≤ ρ) (q : S.H),
        qAll S ⟨S.sliceCollar.map (horizonMk S ρ q), (S.sliceCollar_mem_slice_iff ρ q).mpr hρ⟩ =
        Φ_col (ρ, hm.s q) := fun ρ hρ q => by
      obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q
      have hcl : clampS (hm.s q) = hm.s q := by
        dsimp only [clampS]
        rw [min_eq_right (hm.s_mem q).2, max_eq_right (hm.s_mem q).1]
      have hmx : max 0 ρ = ρ := max_eq_right hρ
      symm
      exact ((sliceAllAction S).proj_eq_iff _ _).mpr ⟨θ₁, θ₂, Subtype.ext (by
        change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 ρ) (hm.γ (clampS (hm.s q))))) =
          S.sliceCollar.map (horizonMk S ρ q)
        rw [hcl, hmx]
        exact S.sliceCollar_axial θ₁ θ₂ ρ (hm.γ (hm.s q)) q hθ)⟩
    have hΦcol_0 : Φ_col (0, s₀) = qAll S p₀ := by
      have h1 := hΦcol_eq_of_s 0 le_rfl q₀
      rw [← h1]
      congr 1; apply Subtype.ext
      change S.sliceCollar.map (0, q₀) = p₀.1
      rw [S.sliceCollar_zero, hq₀_eq]
    have hΦ_nhds : Φ_col ⁻¹' U ∈ 𝓝 ((0 : ℝ), s₀) :=
      (hU.preimage hΦcol_cont).mem_nhds (by change Φ_col (0, s₀) ∈ U; rw [hΦcol_0]; exact hy)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hΦ_nhds
    rcases hΦ_nhds with ⟨A₁, hA₁, A₂, hA₂, hA_sub⟩
    obtain ⟨r₁', hr1'_pos, hr1'⟩ := Metric.mem_nhds_iff.mp hA₁
    obtain ⟨r₂, hr2_pos, hr2⟩ := Metric.mem_nhds_iff.mp hA₂
    let r₁ : ℝ := min r₁' r_col
    have hr1_pos : 0 < r₁ := lt_min hr1'_pos hrcol_pos
    -- Cut out open neighborhood `W` in `BAll S` using the embedding `S.sliceCollar.map`
    let V_cyl : Set (HorizonCylinder S.H) := {x | x.1 < r₁ ∧ |hm.s x.2 - s₀| < r₂}
    have hVcyl_o : IsOpen V_cyl :=
      (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt ((hm.s_cont.comp continuous_snd).sub continuous_const).abs continuous_const)
    obtain ⟨V_M, hVM_o, hVM_eq⟩ :=
      S.sliceCollar.embedded.isEmbedding.isInducing.isOpen_iff.mp hVcyl_o
    let U_M : Set S.M := U_col ∩ V_M
    have hUM_o : IsOpen U_M := hUcol_open.inter hVM_o
    let W_slice : Set S.slice := Subtype.val ⁻¹' U_M
    have hWslice_o : IsOpen W_slice := hUM_o.preimage continuous_subtype_val
    let W : Set (BAll S) := qAll S '' W_slice
    have hW_o : IsOpen W := (sliceAllAction S).isOpenMap_proj _ hWslice_o
    have hy_W : qAll S p₀ ∈ W := by
      refine ⟨p₀, ⟨?_, ?_⟩, rfl⟩
      · rw [← hq₀_eq]; exact hH_sub_Ucol ⟨q₀, rfl⟩
      · have h0_in : horizonMk S 0 q₀ ∈ S.sliceCollar.map ⁻¹' V_M := by
          rw [hVM_eq]; exact ⟨hr1_pos, by simpa [s₀, horizonMk] using hr2_pos⟩
        change p₀.1 ∈ V_M; rw [← hq₀_eq, ← S.sliceCollar_zero q₀]; exact h0_in
    have hW_sub_U : W ⊆ U := by
      rintro _ ⟨p, ⟨hp_col, hp_VM⟩, rfl⟩
      have hp_rng : p.1 ∈ Set.range S.sliceCollar.map := hUcol_sub_range ⟨hp_col, p.2⟩
      obtain ⟨⟨ρ, q⟩, hρq⟩ := hp_rng
      have hρ_nn : 0 ≤ ρ := (S.sliceCollar_mem_slice_iff ρ q).mp (hρq.symm ▸ p.2)
      have hρq_V : horizonMk S ρ q ∈ V_cyl := by
        rw [← hVM_eq]; change S.sliceCollar.map (ρ, q) ∈ V_M; rwa [hρq]
      have hpeq : qAll S p = Φ_col (ρ, hm.s q) := by
        have h1 : p = ⟨S.sliceCollar.map (horizonMk S ρ q), (S.sliceCollar_mem_slice_iff ρ q).mpr hρ_nn⟩ :=
          Subtype.ext hρq.symm
        rw [h1]; exact hΦcol_eq_of_s ρ hρ_nn q
      rw [hpeq]
      refine hA_sub ⟨hr1' ?_, hr2 ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ_nn]
        exact lt_of_lt_of_le hρq_V.1 (min_le_left _ _)
      · rw [Metric.mem_ball, Real.dist_eq]; exact hρq_V.2
    -- Identify `W ∩ BAllRegSet S = Φ_col '' (Ioo 0 r₁ ×ˢ Ioo a b)`
    let a : ℝ := max 0 (s₀ - r₂)
    let b : ℝ := min hm.L_H (s₀ + r₂)
    have hab : a < b := by
      dsimp only [a, b]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hm.L_H_pos, by linarith [hs0_mem.1]⟩, ⟨by linarith [hs0_mem.2], by linarith⟩⟩
    have hvL_ne : vL ≠ (0, 0) := by
      intro h; have h1 := hvL_prim; rw [h] at h1; simp [PrimitiveLatticeVec] at h1
    have hvR_ne : vR ≠ (0, 0) := by
      intro h; have h1 := hvR_prim; rw [h] at h1; simp [PrimitiveLatticeVec] at h1
    have hWreg_eq : W ∩ BAllRegSet S = Φ_col '' (Set.Ioo 0 r₁ ×ˢ Set.Ioo a b) := by
      ext z; constructor
      · rintro ⟨⟨p, ⟨hp_col, hp_VM⟩, rfl⟩, hz_reg⟩
        have hp_reg : p.1 ∈ regularExterior S := (qAll_mem_BAllRegSet_iff S p).mp hz_reg
        have hp_rng : p.1 ∈ Set.range S.sliceCollar.map := hUcol_sub_range ⟨hp_col, p.2⟩
        obtain ⟨⟨ρ, q⟩, hρq⟩ := hp_rng
        have hρ_nn : 0 ≤ ρ := (S.sliceCollar_mem_slice_iff ρ q).mp (hρq.symm ▸ p.2)
        have hρ_pos : 0 < ρ := by
          refine lt_of_le_of_ne hρ_nn (fun h0 => ?_)
          have hmem_hor : p.1 ∈ Set.range S.horizonEmb := ⟨q, by rw [← S.sliceCollar_zero q, h0, hρq]⟩
          rw [S.horizonEmb_range] at hmem_hor
          change p.1 ∈ S.slice ∩ frontier S.exterior at hmem_hor
          rw [(isOpen_exterior S).frontier_eq] at hmem_hor
          exact hmem_hor.2.2 hp_reg.1
        have hρq_V : horizonMk S ρ q ∈ V_cyl := by
          rw [← hVM_eq]; change S.sliceCollar.map (ρ, q) ∈ V_M; rwa [hρq]
        have hq_reg : IsRegularH S q :=
          (sliceCollar_mem_regularExterior_iff S hρ_pos q).mp (hρq.symm ▸ hp_reg)
        have hs_pos : 0 < hm.s q := by
          refine lt_of_le_of_ne (hm.s_mem q).1 (fun h0 => ?_)
          have hc0 := (isRegularH_iff_ambient S q).mp hq_reg ![(vL.1 : ℝ), (vL.2 : ℝ)]
            (hm.s_pole_left q h0.symm)
          have h1 : (vL.1 : ℝ) = 0 := congrFun hc0 0
          have h2 : (vL.2 : ℝ) = 0 := congrFun hc0 1
          exact hvL_ne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
        have hs_lt : hm.s q < hm.L_H := by
          refine lt_of_le_of_ne (hm.s_mem q).2 (fun hL => ?_)
          have hc0 := (isRegularH_iff_ambient S q).mp hq_reg ![(vR.1 : ℝ), (vR.2 : ℝ)]
            (hm.s_pole_right q hL)
          have h1 : (vR.1 : ℝ) = 0 := congrFun hc0 0
          have h2 : (vR.2 : ℝ) = 0 := congrFun hc0 1
          exact hvR_ne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
        have hpeq : qAll S p = Φ_col (ρ, hm.s q) := by
          have h1 : p = ⟨S.sliceCollar.map (horizonMk S ρ q), (S.sliceCollar_mem_slice_iff ρ q).mpr hρ_nn⟩ :=
            Subtype.ext hρq.symm
          rw [h1]; exact hΦcol_eq_of_s ρ hρ_nn q
        have hsq_lt : |hm.s q - s₀| < r₂ := hρq_V.2
        refine ⟨(ρ, hm.s q), ⟨⟨hρ_pos, hρq_V.1⟩, ?_, ?_⟩, hpeq.symm⟩
        · dsimp only [a]; rw [max_lt_iff]; exact ⟨hs_pos, by linarith [(abs_lt.mp hsq_lt).1]⟩
        · dsimp only [b]; rw [lt_min_iff]; exact ⟨hs_lt, by linarith [(abs_lt.mp hsq_lt).2]⟩
      · rintro ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
        have htL : t < hm.L_H := lt_of_lt_of_le ht.2 (min_le_left _ _)
        have hts : |t - s₀| < r₂ := by
          rw [abs_lt]
          have h1 : s₀ - r₂ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          have h2 : t < s₀ + r₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hcl : clampS t = t := by
          dsimp only [clampS]; rw [min_eq_right htL.le, max_eq_right ht0.le]
        have hmx : max 0 ρ = ρ := max_eq_right hρ.1.le
        have hs_γ : hm.s (hm.γ t) = t := hm.s_γ t ⟨ht0.le, htL.le⟩
        have hp_col : S.sliceCollar.map (horizonMk S ρ (hm.γ t)) ∈ U_col :=
          hrcol ρ (by rw [abs_of_pos hρ.1]; exact lt_of_lt_of_le hρ.2 (min_le_right _ _)) (hm.γ t)
        have hp_VM : S.sliceCollar.map (horizonMk S ρ (hm.γ t)) ∈ V_M := by
          change horizonMk S ρ (hm.γ t) ∈ S.sliceCollar.map ⁻¹' V_M
          rw [hVM_eq]; exact ⟨hρ.2, by change |hm.s (hm.γ t) - s₀| < r₂; rw [hs_γ]; exact hts⟩
        have hγ_reg : IsRegularH S (hm.γ t) :=
          (isRegularH_iff_ambient S (hm.γ t)).mpr
            (hm.s_open_regular (hm.γ t) (by rw [hs_γ]; exact ⟨ht0, htL⟩))
        have hp_reg : S.sliceCollar.map (horizonMk S ρ (hm.γ t)) ∈ regularExterior S :=
          (sliceCollar_mem_regularExterior_iff S hρ.1 (hm.γ t)).mpr hγ_reg
        have hΦ_val : Φ_col (ρ, t) =
            qAll S ⟨S.sliceCollar.map (horizonMk S ρ (hm.γ t)),
              (S.sliceCollar_mem_slice_iff ρ (hm.γ t)).mpr hρ.1.le⟩ := by
          dsimp only [Φ_col]; congr 1; apply Subtype.ext
          change S.sliceCollar.map (max 0 ρ, hm.γ (clampS t)) =
            S.sliceCollar.map (horizonMk S ρ (hm.γ t))
          rw [hcl, hmx]; rfl
        rw [hΦ_val]
        refine ⟨⟨_, ⟨hp_col, hp_VM⟩, rfl⟩, (qAll_mem_BAllRegSet_iff S _).mpr hp_reg⟩
    have hW_conn : IsConnected (W ∩ BAllRegSet S) := by
      rw [hWreg_eq]
      exact ((isConnected_Ioo hr1_pos).prod (isConnected_Ioo hab)).image Φ_col hΦcol_cont.continuousOn
    exact ⟨W, hW_o, hy_W, hW_sub_U, hW_conn⟩

end LocalBRegConnected

/-! ## Section 4: Boundary Cut-Point Obstruction (`no_boundary_path_connecting_sides`) -/

section CutPointObstruction

/-- Smooth local immersion comparison between an `OpenAxisSliceChart`'s slice ray
`(r, z) ↦ C.sliceMap (r₀ + r, 0, z)` (`0 < r₀ < C.δ`) and a `RegularSliceChart` `C_*` at
`q_* = C.sliceMap (r₀, 0, 0)`. -/
private theorem openAxis_sliceMap_hasFDerivAt_equiv {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {r₀ : ℝ} (hr0_pos : 0 < r₀) (hr0_lt : r₀ < C.δ)
    (C_star : RegularSliceChart S (C.sliceMap (r₀, 0, 0))) :
    let hm1 : C_star.m = 1 := regularSliceChart_m_eq_one C_star
    let f : Plane → Plane := fun w => (C_star.freeChart hm1) (qInt S (C.sliceMap (r₀ + w.1, 0, w.2)))
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt f (L : Plane →L[ℝ] Plane) (0, 0) := by
  intro hm1 f
  let q_star : S.SliceInt := C.sliceMap (r₀, 0, 0)
  let G4 : Coord4 → S.SliceInt := fun x =>
    axialSlice S (x 0) (x 1) (C.sliceMap (r₀ + x 2, 0, x 3))
  let F4 : Coord4 → S.SliceInt := fun x =>
    axialSlice S (x 0) (x 1) (C_star.sliceMap (x 2, x 3))
  have hG4_0 : G4 0 = q_star := by simp [G4, q_star, axialSlice_zero]
  have hF4_0 : F4 0 = q_star := by simp [F4, q_star, C_star.sliceMap_zero, axialSlice_zero]
  -- Smoothness of `G4` near `0`
  have hG4_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ G4 0 := by
    let D : Set Coord4 := {x : Coord4 | (r₀ + x 2) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2 ∧ |x 3| < C.δ}
    have hD_o : IsOpen D :=
      (isOpen_lt (((continuous_const.add (continuous_apply (2 : Fin 4))).pow 2).add continuous_const)
        continuous_const).inter (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const)
    have h0_D : (0 : Coord4) ∈ D := by
      simp [D, sq_lt_sq₀ hr0_pos.le C.δ_pos.le, hr0_lt, C.δ_pos]
    have hsl : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (r₀ + x 2, 0, x 3)) D :=
      C.sliceMap_smooth.comp
        ((contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4))).prodMk
          (contDiff_const.prodMk (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))).contMDiff.contMDiffOn
        (fun _ hx => hx)
    have h01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) D :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    exact ((axialSlice_smooth S).comp_contMDiffOn (h01.prodMk hsl)).contMDiffAt (hD_o.mem_nhds h0_D)
  -- Bijectivity of `mfderiv G4 0`: factor via `C.F4_diffeo_all` using `C.unimodular`!
  have hG4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) G4 0) := by
    let F4_C : Coord4 → S.SliceInt := fun y =>
      axialSlice S ((C.u.1 : ℝ) * y 0) ((C.u.2 : ℝ) * y 0) (C.sliceMap (y 1, y 2, y 3))
    -- Invertible linear change of angles `(x 0, x 1) = a • C.u + b • v` using `v.1 * C.u.2 - v.2 * C.u.1 = 1`
    let aFn : Coord4 → ℝ := fun x => -(v.2 : ℝ) * x 0 + (v.1 : ℝ) * x 1
    let bFn : Coord4 → ℝ := fun x => (C.u.2 : ℝ) * x 0 - (C.u.1 : ℝ) * x 1
    have hdet_r : (v.1 : ℝ) * (C.u.2 : ℝ) - (v.2 : ℝ) * (C.u.1 : ℝ) = 1 := by
      exact_mod_cast C.unimodular
    have hab_eq1 : ∀ x : Coord4, (C.u.1 : ℝ) * aFn x + (v.1 : ℝ) * bFn x = x 0 := fun x => by
      dsimp only [aFn, bFn]; linear_combination x 0 * hdet_r
    have hab_eq2 : ∀ x : Coord4, (C.u.2 : ℝ) * aFn x + (v.2 : ℝ) * bFn x = x 1 := fun x => by
      dsimp only [aFn, bFn]; linear_combination x 1 * hdet_r
    let Ψ_tr : Coord4 → Coord4 := fun x =>
      ![aFn x, Real.cos (bFn x) * (r₀ + x 2), Real.sin (bFn x) * (r₀ + x 2), x 3]
    have hΨ_0 : Ψ_tr 0 = ![0, r₀, 0, 0] := by
      ext i; fin_cases i <;> simp [Ψ_tr, aFn, bFn]
    have hG4_eq : G4 =ᶠ[𝓝 (0 : Coord4)] F4_C ∘ Ψ_tr := by
      let D : Set Coord4 := {x : Coord4 | (r₀ + x 2) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2 ∧ |x 3| < C.δ}
      have hD_o : IsOpen D :=
        (isOpen_lt (((continuous_const.add (continuous_apply (2 : Fin 4))).pow 2).add continuous_const)
          continuous_const).inter (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const)
      have h0_D : (0 : Coord4) ∈ D := by
        simp [D, sq_lt_sq₀ hr0_pos.le C.δ_pos.le, hr0_lt, C.δ_pos]
      filter_upwards [hD_o.mem_nhds h0_D] with x hx
      dsimp only [G4, F4_C, Ψ_tr, Function.comp_apply]
      rw [← hab_eq1 x, ← hab_eq2 x, axialSlice_add, C.sliceMap_equiv (bFn x) (r₀ + x 2, 0, x 3) hx.1 hx.2]
      simp [mul_zero, sub_zero, add_zero]
    -- Smoothness of `F4_C` at `![0, r₀, 0, 0]` and `Ψ_tr` at `0`
    have hF4C_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_C (Ψ_tr 0) := by
      let ΩC : Set Coord4 := {y : Coord4 | y 1 ^ 2 + y 2 ^ 2 < C.δ ^ 2 ∧ |y 3| < C.δ}
      have hΩC_o : IsOpen ΩC :=
        (isOpen_lt (((continuous_apply (1 : Fin 4)).pow 2).add ((continuous_apply (2 : Fin 4)).pow 2))
          continuous_const).inter (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const)
      have h0_ΩC : Ψ_tr 0 ∈ ΩC := by
        rw [hΨ_0]; simp [ΩC, sq_lt_sq₀ hr0_pos.le C.δ_pos.le, hr0_lt, C.δ_pos]
      have hsm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4_C ΩC := by
        have h123 : ContDiff ℝ ∞ (fun y : Coord4 => (y 1, y 2, y 3)) :=
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).prodMk
            ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
              (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)))
        have h0 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (fun y : Coord4 => ((C.u.1 : ℝ) * y 0, (C.u.2 : ℝ) * y 0)) ΩC :=
          (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn.prodMk
            (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).contMDiff.contMDiffOn
        exact (axialSlice_smooth S).comp_contMDiffOn
          (h0.prodMk (C.sliceMap_smooth.comp h123.contMDiff.contMDiffOn fun _ hy => hy))
      exact (hsm.contMDiffAt (hΩC_o.mem_nhds h0_ΩC)).mdifferentiableAt (by simp)
    -- Compute `fderiv ℝ Ψ_tr 0` explicitly and prove it is bijective!
    let L_Ψ : Coord4 →L[ℝ] Coord4 :=
      ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => (-(v.2 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
                (v.1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)
        | 1 => ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)
        | 2 => (r₀ * (C.u.2 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) -
                (r₀ * (C.u.1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)
        | 3 => ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)
    have hΨ_fd : HasFDerivAt Ψ_tr L_Ψ 0 := by
      have ha_fd : HasFDerivAt aFn
          ((-(v.2 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
            (v.1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).hasFDerivAt (x := (0 : Coord4)) |>.const_mul (-(v.2 : ℝ))).fun_add
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).hasFDerivAt (x := (0 : Coord4)) |>.const_mul (v.1 : ℝ))
      have hb_fd : HasFDerivAt bFn
          ((C.u.2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) -
            (C.u.1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).hasFDerivAt (x := (0 : Coord4)) |>.const_mul (C.u.2 : ℝ)).fun_sub
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).hasFDerivAt (x := (0 : Coord4)) |>.const_mul (C.u.1 : ℝ))
      have hb0 : bFn 0 = 0 := by simp [bFn]
      have hcos_fd : HasFDerivAt (fun x : Coord4 => Real.cos (bFn x)) (0 : Coord4 →L[ℝ] ℝ) (0 : Coord4) := by
        have h := (Real.hasDerivAt_cos (bFn 0)).comp_hasFDerivAt 0 hb_fd
        rw [hb0, Real.sin_zero, neg_zero, zero_smul] at h; exact h
      have hsin_fd : HasFDerivAt (fun x : Coord4 => Real.sin (bFn x))
          ((C.u.2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) -
            (C.u.1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) 0 := by
        have h := (Real.hasDerivAt_sin (bFn 0)).comp_hasFDerivAt 0 hb_fd
        rw [hb0, Real.cos_zero, one_smul] at h; exact h
      have hr2_fd : HasFDerivAt (fun x : Coord4 => r₀ + x 2)
          (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) 0 := by
        have h := (hasFDerivAt_const r₀ (0 : Coord4)).fun_add
          ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).hasFDerivAt (x := (0 : Coord4)))
        rw [zero_add] at h; exact h
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact ha_fd
      · have h := hcos_fd.fun_mul hr2_fd
        simp only [hb0, Real.cos_zero, Pi.zero_apply, add_zero, one_smul, smul_zero, add_zero] at h
        exact h
      · have h := hsin_fd.fun_mul hr2_fd
        simp only [hb0, Real.sin_zero, Pi.zero_apply, add_zero, zero_smul, zero_add] at h
        rw [smul_sub, smul_smul, smul_smul] at h
        exact h
      · exact (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)).hasFDerivAt (x := (0 : Coord4))
    have hLΨ_bij : Function.Bijective L_Ψ := by
      have hinj : Function.Injective L_Ψ := by
        rw [injective_iff_map_eq_zero]
        intro d hd
        have h0 : -(v.2 : ℝ) * d 0 + (v.1 : ℝ) * d 1 = 0 := by simpa [L_Ψ] using congrFun hd 0
        have h1 : d 2 = 0 := by simpa [L_Ψ] using congrFun hd 1
        have h2' : r₀ * ((C.u.2 : ℝ) * d 0 - (C.u.1 : ℝ) * d 1) = 0 := by
          have := congrFun hd 2; simp [L_Ψ] at this; linarith
        have h2 : (C.u.2 : ℝ) * d 0 - (C.u.1 : ℝ) * d 1 = 0 := (mul_eq_zero.mp h2').resolve_left hr0_pos.ne'
        have h3 : d 3 = 0 := by simpa [L_Ψ] using congrFun hd 3
        have hd0 : d 0 = 0 := by linear_combination -d 0 * hdet_r + (C.u.1 : ℝ) * h0 + (v.1 : ℝ) * h2
        have hd1 : d 1 = 0 := by linear_combination -d 1 * hdet_r + (C.u.2 : ℝ) * h0 + (v.2 : ℝ) * h2
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hF4C_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_C (Ψ_tr 0)) := by
      have haux : ∀ {y : Coord4} (hy : y = ![0, r₀, 0, 0]),
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_C ![0, r₀, 0, 0]) →
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4_C y) := by
        rintro _ rfl h; exact h
      exact haux hΨ_0 (C.F4_diffeo (r₀, 0, 0) (by simp [sq_lt_sq₀ hr0_pos.le C.δ_pos.le, hr0_lt])
        (by simp [C.δ_pos]))
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
      (0 : Coord4) hF4C_at hΨ_fd.differentiableAt.mdifferentiableAt
    rw [hΨ_fd.hasMFDerivAt.mfderiv] at hcomp
    have heq := hG4_eq.mfderiv_eq (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4))
    rw [hcomp] at heq
    have haux2 : ∀ {p : S.SliceInt} (hp : G4 0 = p)
        (M1 : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) (G4 0))
        (M2 : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) p),
        HEq M1 M2 → Function.Bijective M2 → Function.Bijective M1 := by
      rintro _ rfl M1 M2 h hbij; rw [eq_of_heq h]; exact hbij
    exact haux2 (hG4_eq.eq_of_nhds) _ _ (heq_of_eq heq) (hF4C_bij.comp hLΨ_bij)
  -- Local inverse of `F4` at `0` (exact same standard descent as in `HorizonMeridian`)
  let ΩF : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C_star.δ ^ 2}
  have hΩF_o : IsOpen ΩF :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have h0_ΩF : (0 : Coord4) ∈ ΩF := by simp [ΩF, sq_pos_of_pos C_star.δ_pos]
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 ΩF := by
    have h01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) ΩF :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have h23 : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) ∞ (fun x : Coord4 => (x 2, x 3)) ΩF :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))).contMDiff.contMDiffOn
    exact (axialSlice_smooth S).comp_contMDiffOn (h01.prodMk (C_star.sliceMap_smooth.comp h23 fun _ hx => hx))
  have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    have h0eq : (![0, 0, (0 : ℝ), 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
    exact h0eq ▸ C_star.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C_star.δ_pos])
  obtain ⟨η, V, hinv_map, hη_pos, hball_sub, hVo, hF0V, himg, _hinj, hleft, hright, _hF4_on, hinv_sm, _hbij_on⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hΩF_o h0_ΩF hF4_sm hF4_bij
  let T : Coord4 → Coord4 := fun x => hinv_map (G4 x)
  have hT_0 : T 0 = 0 := by
    dsimp only [T]; rw [hG4_0, ← hF4_0, hleft 0 (Metric.mem_ball_self hη_pos)]
  have hT_sm : ContDiffAt ℝ ∞ T 0 := by
    have hG4_V : G4 0 ∈ V := by rw [hG4_0, ← hF4_0]; exact hF0V
    exact contMDiffAt_iff_contDiffAt.mp ((hinv_sm.contMDiffAt (hVo.mem_nhds hG4_V)).comp 0 hG4_sm)
  have hT_bij : Function.Bijective (fderiv ℝ T 0) := by
    have hinv_at : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map (G4 0) := by
      have hG4_V : G4 0 ∈ V := by rw [hG4_0, ← hF4_0]; exact hF0V
      exact (hinv_sm.contMDiffAt (hVo.mem_nhds hG4_V)).mdifferentiableAt (by simp)
    have hinv_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map (G4 0)) := by
      have hid : (hinv_map ∘ F4) =ᶠ[𝓝 (0 : Coord4)] id :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)) hleft
      have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
        (0 : Coord4) (by rw [hF4_0, ← hG4_0]; exact hinv_at)
        ((hF4_sm.contMDiffAt (hΩF_o.mem_nhds h0_ΩF)).mdifferentiableAt (by simp))
      rw [hid.mfderiv_eq, mfderiv_id] at hcomp2
      have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map (F4 0)) := by
        intro y
        refine ⟨mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 y, ?_⟩
        exact congrArg (fun M => M y) hcomp2.symm
      have hbij_F : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map (F4 0)) :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      have haux : ∀ {p : S.SliceInt} (hp : F4 0 = p),
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map (F4 0)) →
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) hinv_map p) := by
        rintro _ rfl h; exact h
      exact haux (hF4_0.trans hG4_0.symm) hbij_F
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
      (0 : Coord4) hinv_at (hG4_sm.mdifferentiableAt (by simp))
    have hT_mf : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) T 0 = fderiv ℝ T 0 :=
      (hT_sm.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [← hT_mf, show T = hinv_map ∘ G4 from rfl, hcomp]
    exact hinv_bij.comp hG4_bij
  -- `pr (T x) = f (x 2, x 3)` near `0`!
  let pr : Coord4 →L[ℝ] Plane :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).prod (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4))
  let emb : Plane →L[ℝ] Coord4 :=
    ContinuousLinearMap.pi fun i : Fin 4 =>
      match i with
      | 0 => 0
      | 1 => 0
      | 2 => ContinuousLinearMap.fst ℝ ℝ ℝ
      | 3 => ContinuousLinearMap.snd ℝ ℝ ℝ
  have hT_eq_f : ∀ᶠ x : Coord4 in 𝓝 (0 : Coord4), pr (T x) = f (x 2, x 3) := by
    have hG4_V : ∀ᶠ x : Coord4 in 𝓝 (0 : Coord4), G4 x ∈ V :=
      hG4_sm.continuousAt.eventually (hVo.mem_nhds (by rw [hG4_0, ← hF4_0]; exact hF0V))
    filter_upwards [hG4_V] with x hxV
    have hTx_ball : T x ∈ Metric.ball (0 : Coord4) η := by
      rw [← himg] at hxV; obtain ⟨z, hz, hzx⟩ := hxV
      dsimp only [T]; rw [← hzx, hleft z hz]; exact hz
    have hTx_ΩF : T x ∈ ΩF := hball_sub hTx_ball
    have hFTx : F4 (T x) = G4 x := hright _ hxV
    have hq_eq : qInt S (C.sliceMap (r₀ + x 2, 0, x 3)) = qInt S (C_star.sliceMap (pr (T x))) := by
      calc qInt S (C.sliceMap (r₀ + x 2, 0, x 3))
          = qInt S (G4 x) := ((sliceIntAction S).proj_act (x 0) (x 1) _).symm
        _ = qInt S (F4 (T x)) := by rw [hFTx]
        _ = qInt S (C_star.sliceMap (pr (T x))) := (sliceIntAction S).proj_act (T x 0) (T x 1) _
    dsimp only [f]
    rw [hq_eq]
    exact ((C_star.freeChart hm1).right_inv hTx_ΩF).symm
  have hT_zero_01 : ∀ a b : ℝ, pr (fderiv ℝ T 0 ![a, b, 0, 0]) = (0, 0) := fun a b => by
    have hconst : (fun t : ℝ => pr (T ![t * a, t * b, 0, 0])) =ᶠ[𝓝 (0 : ℝ)] fun _ => f (0, 0) := by
      have hcur : ContinuousAt (fun t : ℝ => (![t * a, t * b, 0, 0] : Coord4)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact continuousAt_id.mul continuousAt_const
        · exact continuousAt_id.mul continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const
      have h0 : (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
      filter_upwards [hcur.eventually (h0 ▸ hT_eq_f)] with t ht
      simpa [pr] using ht
    have hderiv0 : HasDerivAt (fun t : ℝ => pr (T ![t * a, t * b, 0, 0])) (0, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (f (0, 0))).congr_of_eventuallyEq hconst
    have hderiv1 : HasDerivAt (fun t : ℝ => pr (T ![t * a, t * b, 0, 0]))
        (pr (fderiv ℝ T 0 ![a, b, 0, 0])) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => (![t * a, t * b, 0, 0] : Coord4)) ![a, b, 0, 0] 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
        · simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
        · exact hasDerivAt_const 0 0
        · exact hasDerivAt_const 0 0
      have h0 : (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
      have hT0' : HasFDerivAt T (fderiv ℝ T 0) (![(0 : ℝ) * a, (0 : ℝ) * b, 0, 0]) := by
        rw [h0]; exact (hT_sm.differentiableAt (by simp)).hasFDerivAt
      have h1 := hT0'.comp_hasDerivAt 0 hlin
      exact pr.hasFDerivAt.comp_hasDerivAt 0 h1
    exact hderiv1.unique hderiv0
  let L_clm : Plane →L[ℝ] Plane := pr.comp ((fderiv ℝ T 0).comp emb)
  have hL_surj : Function.Surjective L_clm := fun z => by
    obtain ⟨v', hv'⟩ := hT_bij.2 (emb z)
    refine ⟨(v' 2, v' 3), ?_⟩
    have hv_decomp : v' = ![v' 0, v' 1, 0, 0] + emb (v' 2, v' 3) := by ext i; fin_cases i <;> simp [emb]
    have hpr_v : pr (fderiv ℝ T 0 v') = z := by rw [hv']; rfl
    rw [hv_decomp, map_add, map_add, hT_zero_01 (v' 0) (v' 1)] at hpr_v
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, zero_add] at hpr_v
    exact hpr_v
  have hL_bij : Function.Bijective L_clm :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hL_surj, hL_surj⟩
  let L : Plane ≃L[ℝ] Plane := (LinearEquiv.ofBijective L_clm.toLinearMap hL_bij).toContinuousLinearEquiv
  have hfd_f : HasFDerivAt f (L : Plane →L[ℝ] Plane) (0, 0) := by
    have hf_ev : f =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] fun w => pr (T (emb w)) := by
      have hemb0 : emb (0, 0) = 0 := map_zero emb
      filter_upwards [emb.continuous.continuousAt.eventually (hemb0 ▸ hT_eq_f)] with w hw
      simpa [emb] using hw.symm
    have hT0 : HasFDerivAt T (fderiv ℝ T 0) (emb (0, 0)) := by
      rw [show emb (0, 0) = 0 from map_zero emb]
      exact (hT_sm.differentiableAt (by simp)).hasFDerivAt
    exact (pr.hasFDerivAt.comp (0, 0) (hT0.comp (0, 0) emb.hasFDerivAt)).congr_of_eventuallyEq hf_ev
  exact ⟨L, hfd_f⟩

/-- Step 11 helper for `no_boundary_path_connecting_sides`: constructs a small circle of radius
`ε` around `(δ₀ / 2, 0)` on which `G = Φ ∘ Rmap` has a continuous angle lift `θ_in` with
nonzero winding `θ_in 1 - θ_in 0 ≠ 0`. -/
private theorem cutPoint_small_circle_winding_ne_zero {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_δ : δ₀ < C.δ / 2)
    (C_star : RegularSliceChart S (C.sliceMap (δ₀ / 2, 0, 0)))
    (Φ : BAll S → ℂ) (r_k : ℝ) (hrk_pos : 0 < r_k)
    (hΦ_near : ∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
      Φ (inclIntToAll S (qInt S (C_star.sliceMap w))) = planeToC w / (‖planeToC w‖ : ℂ))
    (hG_cont : ContinuousOn (fun p : Plane => Φ (inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))))
      {p : Plane | p.1 ∈ Set.Icc 0 δ₀ ∧ p.2 ∈ Set.Icc (-δ₀) δ₀ ∧ p ≠ (δ₀ / 2, 0)}) :
    ∃ (ε : ℝ) (θ_in : unitInterval → ℝ),
      0 < ε ∧ ε < δ₀ / 2 ∧ ε < δ₀ - δ₀ / 2 ∧ ε < δ₀ ∧
      Continuous θ_in ∧
      (∀ s : unitInterval,
        Φ (inclIntToAll S (qInt S (C.sliceMap
          (δ₀ / 2 + ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4), 0,
           ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))))) =
        Complex.exp ((θ_in s : ℂ) * Complex.I)) ∧
      θ_in 1 - θ_in 0 ≠ 0 := by
  have hm1 : C_star.m = 1 := regularSliceChart_m_eq_one C_star
  let Rmap : Plane → BAll S := fun p => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))
  let G : Plane → ℂ := fun p => Φ (Rmap p)
  obtain ⟨L, hL_fd⟩ :=
    openAxis_sliceMap_hasFDerivAt_equiv C (half_pos hδ0_pos) (by linarith [C.δ_pos]) C_star
  let f : Plane → Plane := fun w => (C_star.freeChart hm1) (qInt S (C.sliceMap (δ₀ / 2 + w.1, 0, w.2)))
  have hf_0 : f (0, 0) = (0, 0) := by
    dsimp only [f]; simp [C_star.freeChart_center hm1]
  have hL_c_pos : 0 < ‖(L.symm : Plane →L[ℝ] Plane)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr fun h0 => by
      have h1 : (L.symm : Plane →L[ℝ] Plane) (L (1, 0)) = 0 := by rw [h0]; rfl
      change L.symm (L (1, 0)) = 0 at h1
      rw [L.symm_apply_apply] at h1
      exact one_ne_zero (congrArg Prod.fst h1))
  let c_L : ℝ := ‖(L.symm : Plane →L[ℝ] Plane)‖⁻¹
  have hL_lower : ∀ w : Plane, c_L * ‖w‖ ≤ ‖L w‖ := fun w => by
    have h := (L.symm : Plane →L[ℝ] Plane).le_opNorm (L w)
    change ‖L.symm (L w)‖ ≤ ‖(L.symm : Plane →L[ℝ] Plane)‖ * ‖L w‖ at h
    rw [L.symm_apply_apply] at h
    have hnpos : 0 < ‖(L.symm : Plane →L[ℝ] Plane)‖ := inv_pos.mp hL_c_pos
    rw [show c_L = ‖(L.symm : Plane →L[ℝ] Plane)‖⁻¹ from rfl, inv_mul_le_iff₀ hnpos]
    linarith
  have hsmall := (Asymptotics.isLittleO_iff.mp hL_fd.isLittleO) (show 0 < c_L / 4 by positivity)
  have hf_cont0 : ContinuousAt f (0, 0) := hL_fd.continuousAt
  have hf_rk : {w : Plane | ‖planeToC (f w)‖ ≤ r_k} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hc : ContinuousAt (fun w : Plane => ‖planeToC (f w)‖) (0, 0) :=
      (planeToC.continuous.continuousAt.comp hf_cont0).norm
    exact hc.preimage_mem_nhds (Iic_mem_nhds (by
      rw [hf_0, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, map_zero, norm_zero]
      exact hrk_pos))
  have h_in_src : {w : Plane | qInt S (C.sliceMap (δ₀ / 2 + w.1, 0, w.2)) ∈ (C_star.freeChart hm1).source} ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hmap_c : ContinuousAt (fun w : Plane => qInt S (C.sliceMap (δ₀ / 2 + w.1, 0, w.2))) (0, 0) := by
      have h1 : ContinuousAt (fun w : Plane => (δ₀ / 2 + w.1, (0 : ℝ), w.2)) (0, 0) :=
        (continuousAt_const.add continuousAt_fst).prodMk (continuousAt_const.prodMk continuousAt_snd)
      have hdom_o : IsOpen {z : ℝ × ℝ × ℝ | z.1 ^ 2 + z.2.1 ^ 2 < C.δ ^ 2 ∧ |z.2.2| < C.δ} :=
        (isOpen_lt ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
          continuous_const).inter (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)
      exact (sliceIntAction S).continuous_proj.continuousAt.comp
        ((C.sliceMap_smooth.continuousOn.continuousAt
          (hdom_o.mem_nhds ⟨by simp [sq_lt_sq₀ (half_pos hδ0_pos).le C.δ_pos.le]; linarith [C.δ_pos],
            by simp [C.δ_pos]⟩)).comp h1)
    have h0_mem_src : qInt S (C.sliceMap (δ₀ / 2 + (0 : ℝ), 0, 0)) ∈ (C_star.freeChart hm1).source := by
      have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ (C_star.freeChart hm1).target := by
        change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C_star.δ ^ 2; simp [sq_pos_of_pos C_star.δ_pos]
      have hm_src := (C_star.freeChart hm1).map_target h0_tgt
      rw [C_star.freeChart_symm_eq hm1 (0, 0), C_star.sliceMap_zero] at hm_src
      simpa [add_zero] using hm_src
    exact hmap_c.preimage_mem_nhds ((C_star.freeChart hm1).open_source.mem_nhds h0_mem_src)
  obtain ⟨r_sm, hrsm_pos, hrsm⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hsmall (Filter.inter_mem hf_rk h_in_src))
  let ε : ℝ := min (r_sm / 2) (δ₀ / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hrsm_pos) (by linarith)
  have hε_l : ε < δ₀ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε_r : ε < δ₀ - δ₀ / 2 := by linarith
  have hε_v : ε < δ₀ := by linarith
  let circ : unitInterval → Plane := fun s =>
    (ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
     ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))
  let circ_sh : unitInterval → Plane := fun s => (δ₀ / 2 + (circ s).1, (circ s).2)
  have hcirc_cont : Continuous circ :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))).prodMk
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  have hcirc_norm_le : ∀ s : unitInterval, ‖circ s‖ ≤ ε := fun s => by
    rw [Prod.norm_def]
    exact max_le
      (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
          nlinarith [Real.abs_cos_le_one (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)])
      (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
          nlinarith [Real.abs_sin_le_one (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)])
  have hcirc_norm_ge : ∀ s : unitInterval, ε / 2 ≤ ‖circ s‖ := fun s => by
    have hsq : (circ s).1 ^ 2 + (circ s).2 ^ 2 = ε ^ 2 := by
      dsimp only [circ]
      calc (ε * Real.cos _) ^ 2 + (ε * Real.sin _) ^ 2
          = ε ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
        _ = ε ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    by_contra hlt; push Not at hlt
    have h1 : |(circ s).1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : |(circ s).2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hs1 : (circ s).1 ^ 2 < (ε / 2) ^ 2 := by nlinarith [sq_abs (circ s).1, abs_nonneg (circ s).1]
    have hs2 : (circ s).2 ^ 2 < (ε / 2) ^ 2 := by nlinarith [sq_abs (circ s).2, abs_nonneg (circ s).2]
    nlinarith
  have hcirc_in_ball : ∀ s : unitInterval, circ s ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_sm := fun s => by
    change dist (circ s) (0 : Plane) < r_sm
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hcirc_norm_le s) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hcirc_ne : ∀ s : unitInterval, circ s ≠ (0, 0) := fun s h0 => by
    have := hcirc_norm_ge s
    rw [h0, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, norm_zero] at this
    linarith
  have hf_circ_ne : ∀ s : unitInterval, f (circ s) ≠ (0, 0) := fun s h0 => by
    have hsm : ‖f (circ s) - f (0, 0) - L (circ s - (0, 0))‖ ≤ c_L / 4 * ‖circ s - (0, 0)‖ :=
      (hrsm (hcirc_in_ball s)).1
    rw [hf_0, h0, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_self, sub_zero, zero_sub,
      norm_neg] at hsm
    have hlo := hL_lower (circ s)
    have hpos : 0 < ‖circ s‖ := lt_of_lt_of_le (half_pos hε_pos) (hcirc_norm_ge s)
    nlinarith
  let g_lin : unitInterval → ℂ := fun s => planeToC (L (circ s)) / (‖planeToC (L (circ s))‖ : ℂ)
  have hG_circ_eq : ∀ s : unitInterval,
      G (circ_sh s) = planeToC (f (circ s)) / (‖planeToC (f (circ s))‖ : ℂ) := fun s => by
    have hsrc := (hrsm (hcirc_in_ball s)).2.2
    have hle := (hrsm (hcirc_in_ball s)).2.1
    have hleft : qInt S (C.sliceMap (δ₀ / 2 + (circ s).1, 0, (circ s).2)) =
        qInt S (C_star.sliceMap (f (circ s))) := ((C_star.freeChart hm1).left_inv hsrc).symm
    dsimp only [G, Rmap, circ_sh]
    rw [hleft]
    exact hΦ_near (f (circ s)) (hf_circ_ne s) hle
  have hL_circ_ne : ∀ s : unitInterval, planeToC (L (circ s)) ≠ 0 := fun s h0 => by
    have h := congrArg cToPlane h0; rw [cToPlane_planeToC, map_zero] at h
    exact hcirc_ne s (L.injective (h.trans (map_zero L).symm))
  have hclose_circ : ∀ s : unitInterval, ‖G (circ_sh s) - g_lin s‖ < 1 := fun s => by
    rw [hG_circ_eq s]
    set u : ℂ := planeToC (f (circ s))
    set v_c : ℂ := planeToC (L (circ s))
    have hv_pos : 0 < ‖v_c‖ := norm_pos_iff.mpr (hL_circ_ne s)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 => by
      have h := congrArg cToPlane h0; rw [cToPlane_planeToC, map_zero] at h
      exact hf_circ_ne s h
    have hpl_sqrt2 : ∀ w : Plane, ‖planeToC w‖ ≤ Real.sqrt 2 * ‖w‖ := fun w => by
      have h1 : ‖planeToC w‖ = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [planeToC, sq]
      rw [h1, Real.sqrt_le_left (by positivity)]
      rw [mul_pow, Real.sq_sqrt (by norm_num), Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha : |w.1| ≤ max |w.1| |w.2| := le_max_left _ _
      have hb : |w.2| ≤ max |w.1| |w.2| := le_max_right _ _
      nlinarith [sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2]
    have hpl_ge : ∀ w : Plane, ‖w‖ ≤ ‖planeToC w‖ := fun w => by
      have h1 : ‖planeToC w‖ = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [planeToC, sq]
      rw [h1, Real.le_sqrt (norm_nonneg w) (by positivity), Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total |w.1| |w.2| with h | h
      · rw [max_eq_right h]; nlinarith [sq_abs w.2, sq_nonneg w.1]
      · rw [max_eq_left h]; nlinarith [sq_abs w.1, sq_nonneg w.2]
    have hsm : ‖f (circ s) - f (0, 0) - L (circ s - (0, 0))‖ ≤ c_L / 4 * ‖circ s - (0, 0)‖ :=
      (hrsm (hcirc_in_ball s)).1
    rw [hf_0, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero, sub_zero] at hsm
    have hdiff_lt : ‖u - v_c‖ < ‖v_c‖ / 2 := by
      have h1 : ‖u - v_c‖ ≤ Real.sqrt 2 * (c_L / 4 * ‖circ s‖) := by
        calc ‖u - v_c‖ = ‖planeToC (f (circ s) - L (circ s))‖ := by rw [map_sub]
          _ ≤ Real.sqrt 2 * ‖f (circ s) - L (circ s)‖ := hpl_sqrt2 _
          _ ≤ Real.sqrt 2 * (c_L / 4 * ‖circ s‖) := mul_le_mul_of_nonneg_left hsm (Real.sqrt_nonneg 2)
      have h2 : c_L * ‖circ s‖ ≤ ‖v_c‖ := (hL_lower (circ s)).trans (hpl_ge (L (circ s)))
      have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpos : 0 < c_L * ‖circ s‖ :=
        mul_pos hL_c_pos (lt_of_lt_of_le (half_pos hε_pos) (hcirc_norm_ge s))
      nlinarith
    have hident : u / (‖u‖ : ℂ) - v_c / (‖v_c‖ : ℂ) =
        ((u - v_c) + ((‖v_c‖ - ‖u‖ : ℝ) : ℂ) * (u / (‖u‖ : ℂ))) / (‖v_c‖ : ℂ) := by
      have hu0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hv0 : (‖v_c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      field_simp [hu0, hv0]; push_cast; ring
    rw [hident, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_lt_one hv_pos]
    have htri : ‖(u - v_c) + ((‖v_c‖ - ‖u‖ : ℝ) : ℂ) * (u / (‖u‖ : ℂ))‖ ≤
        ‖u - v_c‖ + |‖v_c‖ - ‖u‖| := by
      calc ‖(u - v_c) + ((‖v_c‖ - ‖u‖ : ℝ) : ℂ) * (u / (‖u‖ : ℂ))‖
          ≤ ‖u - v_c‖ + ‖((‖v_c‖ - ‖u‖ : ℝ) : ℂ) * (u / (‖u‖ : ℂ))‖ := norm_add_le _ _
        _ = ‖u - v_c‖ + |‖v_c‖ - ‖u‖| * (‖u‖ / ‖u‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hu_pos.le]
        _ = ‖u - v_c‖ + |‖v_c‖ - ‖u‖| := by rw [div_self hu_pos.ne', mul_one]
    have hrev : |‖v_c‖ - ‖u‖| ≤ ‖u - v_c‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v_c
    linarith
  have hGcirc_cont : Continuous (fun s : unitInterval => G (circ_sh s)) :=
    hG_cont.comp_continuous (continuous_const.add (continuous_fst.comp hcirc_cont) |>.prodMk
      (continuous_snd.comp hcirc_cont)) fun s => by
      change (δ₀ / 2 + (circ s).1) ∈ Set.Icc 0 δ₀ ∧ (circ s).2 ∈ Set.Icc (-δ₀) δ₀ ∧
        (δ₀ / 2 + (circ s).1, (circ s).2) ≠ (δ₀ / 2, 0)
      have h1 : |(circ s).1| ≤ ε := le_trans (by rw [← Real.norm_eq_abs]; exact le_max_left _ _) (hcirc_norm_le s)
      have h2 : |(circ s).2| ≤ ε := le_trans (by rw [← Real.norm_eq_abs]; exact le_max_right _ _) (hcirc_norm_le s)
      refine ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
        ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩, fun heq => ?_⟩
      have hfst : δ₀ / 2 + (circ s).1 = δ₀ / 2 := congrArg Prod.fst heq
      have hsnd : (circ s).2 = 0 := congrArg Prod.snd heq
      exact hcirc_ne s (Prod.ext (show (circ s).1 = 0 by linarith) hsnd)
  have hGcirc_norm : ∀ s : unitInterval, ‖G (circ_sh s)‖ = 1 := fun s => by
    rw [hG_circ_eq s, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr fun h0 => by
        have h := congrArg cToPlane h0; rw [cToPlane_planeToC, map_zero] at h
        exact hf_circ_ne s h)]
  have hglin_cont : Continuous g_lin :=
    (planeToC.continuous.comp (L.continuous.comp hcirc_cont)).div
      (Complex.continuous_ofReal.comp (planeToC.continuous.comp (L.continuous.comp hcirc_cont)).norm)
      (fun s => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hL_circ_ne s)))
  have hglin_norm : ∀ s : unitInterval, ‖g_lin s‖ = 1 := fun s => by
    dsimp only [g_lin]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hL_circ_ne s))]
  have hcirc_loop : circ 1 = circ 0 := by
    ext
    · change ε * Real.cos (2 * Real.pi * 1 - 3 * Real.pi / 4) = ε * Real.cos (2 * Real.pi * 0 - 3 * Real.pi / 4)
      have h : 2 * Real.pi * 1 - 3 * Real.pi / 4 = (2 * Real.pi * 0 - 3 * Real.pi / 4) + 2 * Real.pi := by ring
      rw [h, Real.cos_add_two_pi]
    · change ε * Real.sin (2 * Real.pi * 1 - 3 * Real.pi / 4) = ε * Real.sin (2 * Real.pi * 0 - 3 * Real.pi / 4)
      have h : 2 * Real.pi * 1 - 3 * Real.pi / 4 = (2 * Real.pi * 0 - 3 * Real.pi / 4) + 2 * Real.pi := by ring
      rw [h, Real.sin_add_two_pi]
  obtain ⟨θ_in, hθin_cont, hθin_lift⟩ := exists_unitInterval_angle_lift hGcirc_cont hGcirc_norm
  obtain ⟨θ_lin, hθlin_cont, hθlin_lift⟩ := exists_unitInterval_angle_lift hglin_cont hglin_norm
  have hw_eq := winding_eq_of_norm_sub_lt_one hGcirc_cont hglin_cont hGcirc_norm hglin_norm
    (by dsimp only [circ_sh]; rw [hcirc_loop]) (by dsimp only [g_lin]; rw [hcirc_loop])
    hclose_circ hθin_cont hθlin_cont hθin_lift hθlin_lift
  have hw_ne := winding_circle_linear_equiv L hε_pos hθlin_cont hθlin_lift
  exact ⟨ε, θ_in, hε_pos, hε_l, hε_r, hε_v, hθin_cont, hθin_lift, fun h0 => hw_ne (hw_eq.symm.trans h0)⟩

/-- Steps 7–10 helper for `no_boundary_path_connecting_sides`: constructs continuous angle lifts
`θB, θR, θT, θL` of `G = Φ ∘ Rmap` along the four outer sides of `[0, δ₀] × [-δ₀, δ₀]` whose
total winding vanishes. -/
private theorem cutPoint_outer_winding_zero {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_δ : δ₀ < C.δ / 2)
    (Φ Ψ : BAll S → ℂ)
    (hΨ_cont : Continuous Ψ) (hΨ_norm : ∀ y : BAll S, ‖Ψ y‖ = 1)
    (hΦ_bdy : ∀ y ∈ BAllBdySet S, Φ y = 1)
    (hRmap_inj : Set.InjOn (fun p : Plane => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))) (HalfDisk C.δ))
    (hRmap_cont : ContinuousOn (fun p : Plane => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))) (HalfDisk C.δ))
    (hRmap_reg_iff : ∀ p ∈ HalfDisk C.δ,
      inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2))) ∈ BAllRegSet S ↔ 0 < p.1)
    (hΨ_outside_Uin : ∀ y : BAll S,
      y ∉ (fun p : Plane => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))) ''
        {p : Plane | 0 ≤ p.1 ∧ p.1 < 3 * δ₀ / 4 ∧ |p.2| < 3 * δ₀ / 4} → Ψ y = Φ y)
    (P : Path (inclIntToAll S (qInt S (C.sliceMap (0, 0, -δ₀))))
      (inclIntToAll S (qInt S (C.sliceMap (0, 0, δ₀)))))
    (hP_bdy_out : ∀ t : unitInterval, P t ∈ BAllBdySet S ∧
      P t ∉ (fun p : Plane => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))) ''
        {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ 3 * δ₀ / 4 ∧ |p.2| ≤ 3 * δ₀ / 4}) :
    ∃ (θB θR θT θL : unitInterval → ℝ),
      Continuous θB ∧ Continuous θR ∧ Continuous θT ∧ Continuous θL ∧
      (∀ s : unitInterval, Φ (inclIntToAll S (qInt S (C.sliceMap ((s : ℝ) * δ₀, 0, -δ₀)))) =
        Complex.exp ((θB s : ℂ) * Complex.I)) ∧
      (∀ s : unitInterval, Φ (inclIntToAll S (qInt S (C.sliceMap (δ₀, 0, (2 * (s : ℝ) - 1) * δ₀)))) =
        Complex.exp ((θR s : ℂ) * Complex.I)) ∧
      (∀ s : unitInterval, Φ (inclIntToAll S (qInt S (C.sliceMap ((1 - (s : ℝ)) * δ₀, 0, δ₀)))) =
        Complex.exp ((θT s : ℂ) * Complex.I)) ∧
      (∀ s : unitInterval, Φ (inclIntToAll S (qInt S (C.sliceMap (0, 0, (1 - 2 * (s : ℝ)) * δ₀)))) =
        Complex.exp ((θL s : ℂ) * Complex.I)) ∧
      (θB 1 - θB 0) + (θR 1 - θR 0) + (θT 1 - θT 0) + (θL 1 - θL 0) = 0 := by
  let Rmap : Plane → BAll S := fun p => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))
  let a : ℝ := 3 * δ₀ / 4
  let BoxIn : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ a ∧ |p.2| ≤ a}
  let BoxInOpen : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 < a ∧ |p.2| < a}
  have ha_lt : a < δ₀ := by dsimp only [a]; linarith
  have hBoxIn_sub_H : BoxIn ⊆ HalfDisk C.δ := fun p hp => by
    dsimp only [BoxIn] at hp
    exact ⟨hp.1, by linarith [hp.2.1, C.δ_pos], by linarith [hp.2.2, C.δ_pos]⟩
  let R_in : Set (BAll S) := Rmap '' BoxIn
  let U_in : Set (BAll S) := Rmap '' BoxInOpen
  -- Step 7: Global continuous angle lift `Θ : BReg S → ℝ` of `Ψ` on `BReg S`!
  obtain ⟨Θ, hΘ_cont, hΘ_lift⟩ := exists_angle_lift_BReg S
    (hΨ_cont.comp ((inclIntToAll_isOpenEmbedding S).continuous.comp continuous_subtype_val))
    (fun b => hΨ_norm (inclIntToAll S b.1))
  -- Step 8: Along any boundary point `y ∈ BAllBdySet S \ R_in`, `Θ` is locally `2π k_y + arg(Ψ)`!
  have hloc_k : ∀ y : BAll S, y ∈ BAllBdySet S → y ∉ R_in →
      ∃ (W : Set (BAll S)) (k : ℤ), IsOpen W ∧ y ∈ W ∧
        (∀ x ∈ W, ‖Ψ x - 1‖ < 1) ∧
        (∀ b : BReg S, inclIntToAll S b.1 ∈ W →
          Θ b = 2 * Real.pi * (k : ℝ) + Complex.arg (Ψ (inclIntToAll S b.1))) := by
    intro y hy_bdy hy_notRin
    have hΨy : Ψ y = 1 := by
      have hy_notU : y ∉ U_in := fun h => by
        obtain ⟨p, hp, rfl⟩ := h
        exact hy_notRin ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, rfl⟩
      rw [hΨ_outside_Uin y hy_notU, hΦ_bdy y hy_bdy]
    let V_y : Set (BAll S) := {x : BAll S | ‖Ψ x - 1‖ < 1}
    have hVy_o : IsOpen V_y := isOpen_lt (hΨ_cont.sub continuous_const).norm continuous_const
    have hy_Vy : y ∈ V_y := by change ‖Ψ y - 1‖ < 1; rw [hΨy, sub_self, norm_zero]; exact zero_lt_one
    obtain ⟨W, hW_o, hy_W, hW_sub, hW_conn⟩ := local_BReg_connected_BAll S y hVy_o hy_Vy
    -- Pull back `W ∩ BAllRegSet S` to `BReg S` (connected!)
    let inclReg : BReg S → BAll S := fun b => inclIntToAll S b.1
    have hincl_emb : Topology.IsOpenEmbedding inclReg :=
      (inclIntToAll_isOpenEmbedding S).comp (isOpen_BRegSet S).isOpenEmbedding_subtypeVal
    let W_reg : Set (BReg S) := inclReg ⁻¹' W
    have hWreg_img : inclReg '' W_reg = W ∩ BAllRegSet S := by
      ext z; constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨hb, ⟨b.1, b.2, rfl⟩⟩
      · rintro ⟨hzW, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, hzW, rfl⟩
    have hWreg_conn : IsConnected W_reg := by
      refine ⟨?_, ?_⟩
      · obtain ⟨z, hzW, ⟨x, hx, rfl⟩⟩ := hW_conn.nonempty
        exact ⟨⟨x, hx⟩, hzW⟩
      · intro U₁ U₂ hU₁ hU₂ hcov ⟨b₁, hb₁W, hb₁U⟩ ⟨b₂, hb₂W, hb₂V⟩
        have hcov' : W ∩ BAllRegSet S ⊆ inclReg '' U₁ ∪ inclReg '' U₂ := by
          rintro z ⟨hzW, ⟨x, hx, rfl⟩⟩
          rcases hcov (show (⟨x, hx⟩ : BReg S) ∈ W_reg from hzW) with h1 | h2
          · exact Or.inl ⟨⟨x, hx⟩, h1, rfl⟩
          · exact Or.inr ⟨⟨x, hx⟩, h2, rfl⟩
        obtain ⟨z, ⟨hzW, _⟩, ⟨b₁', hb₁', hz1⟩, ⟨b₂', hb₂', hz2⟩⟩ :=
          hW_conn.isPreconnected (inclReg '' U₁) (inclReg '' U₂)
            (hincl_emb.isOpenMap _ hU₁) (hincl_emb.isOpenMap _ hU₂) hcov'
            ⟨inclReg b₁, ⟨hb₁W, ⟨b₁.1, b₁.2, rfl⟩⟩, ⟨b₁, hb₁U, rfl⟩⟩
            ⟨inclReg b₂, ⟨hb₂W, ⟨b₂.1, b₂.2, rfl⟩⟩, ⟨b₂, hb₂V, rfl⟩⟩
        have hbeq : b₁' = b₂' := hincl_emb.injective (hz1.trans hz2.symm)
        exact ⟨b₁', by rwa [← hz1] at hzW, hb₁', hbeq ▸ hb₂'⟩
    -- Continuous `ℤ`-valued function `d(b) = (Θ b - arg(Ψ(inclReg b))) / (2π)` on `W_reg`!
    let d : BReg S → ℝ := fun b => (Θ b - Complex.arg (Ψ (inclReg b))) / (2 * Real.pi)
    have hd_cont : ContinuousOn d W_reg := by
      intro b hb
      have hslit : Ψ (inclReg b) ∈ Complex.slitPlane := by
        have h1 := mul_star_mem_slitPlane_of_close (w := (1 : ℂ)) (by simp) (hW_sub hb)
        simpa using h1
      have hΨi : ContinuousAt (fun x : BReg S => Ψ (inclReg x)) b :=
        hΨ_cont.continuousAt.comp hincl_emb.continuous.continuousAt
      have hca : ContinuousAt d b :=
        ((hΘ_cont.continuousAt.sub
          ((Complex.continuousAt_arg hslit).comp (f := fun x : BReg S => Ψ (inclReg x)) hΨi)).div_const _)
      exact hca.continuousWithinAt
    have hd_int : ∀ b ∈ W_reg, ∃ k : ℤ, d b = (k : ℝ) := fun b _ => by
      have h1 : Complex.exp ((Θ b : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg (Ψ (inclReg b)) : ℂ) * Complex.I) := by
        rw [← hΘ_lift b]
        have hd := Complex.norm_mul_exp_arg_mul_I (Ψ (inclReg b))
        rw [hΨ_norm (inclReg b), Complex.ofReal_one, one_mul] at hd
        exact hd.symm
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
      have him := congrArg Complex.im hk
      simp at him
      refine ⟨k, ?_⟩
      dsimp only [d]; rw [div_eq_iff (by positivity)]; linarith
    obtain ⟨b₁, hb₁⟩ := hWreg_conn.nonempty
    obtain ⟨k, hk⟩ := hd_int b₁ hb₁
    have hd_const : ∀ b ∈ W_reg, d b = (k : ℝ) := fun b hb => by
      by_contra hne
      obtain ⟨k', hk'⟩ := hd_int b hb
      have hconn_img : IsConnected (d '' W_reg) := hWreg_conn.image d hd_cont
      have hmid : ∃ x ∈ d '' W_reg, ∀ m : ℤ, x ≠ (m : ℝ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hklt : k' < k := by
            have : (k' : ℝ) < (k : ℝ) := by linarith
            exact_mod_cast this
          have hmem : (k' : ℝ) + 1 / 2 ∈ Set.Icc (d b) (d b₁) := by
            rw [hk, hk']; constructor <;> linarith [show (k' : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast hklt]
          refine ⟨(k' : ℝ) + 1 / 2, hconn_img.isPreconnected.Icc_subset ⟨b, hb, rfl⟩ ⟨b₁, hb₁, rfl⟩ hmem,
            fun m hm => ?_⟩
          have : (2 * k' + 1 : ℤ) = 2 * m := by
            have : ((2 * k' + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have hklt : k < k' := by
            have : (k : ℝ) < (k' : ℝ) := by linarith
            exact_mod_cast this
          have hmem : (k : ℝ) + 1 / 2 ∈ Set.Icc (d b₁) (d b) := by
            rw [hk, hk']; constructor <;> linarith [show (k : ℝ) + 1 ≤ (k' : ℝ) by exact_mod_cast hklt]
          refine ⟨(k : ℝ) + 1 / 2, hconn_img.isPreconnected.Icc_subset ⟨b₁, hb₁, rfl⟩ ⟨b, hb, rfl⟩ hmem,
            fun m hm => ?_⟩
          have : (2 * k + 1 : ℤ) = 2 * m := by
            have : ((2 * k + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
      obtain ⟨x, ⟨b', hb', rfl⟩, hx⟩ := hmid
      obtain ⟨m, hm⟩ := hd_int b' hb'
      exact hx m hm
    refine ⟨W, k, hW_o, hy_W, fun x hx => hW_sub hx, fun b hb => ?_⟩
    have hdb := hd_const b hb
    dsimp only [d] at hdb
    rw [div_eq_iff (by positivity)] at hdb
    linarith
  -- Step 9: Propagate `k` constantly along `P : [0, 1] → BAllBdySet S \ R_in`!
  choose W_P k_P hWP_o hWP_mem hWP_close hWP_eq using fun t : unitInterval =>
    hloc_k (P t) (hP_bdy_out t).1 (hP_bdy_out t).2
  have hk_loc_const : ∀ t : unitInterval, ∀ s ∈ P ⁻¹' W_P t, k_P s = k_P t := fun t s hs => by
    have hopen : IsOpen (W_P s ∩ W_P t) := (hWP_o s).inter (hWP_o t)
    have hPs : P s ∈ W_P s ∩ W_P t := ⟨hWP_mem s, hs⟩
    obtain ⟨W', _, _, hW'_sub, hW'_conn⟩ := local_BReg_connected_BAll S (P s) hopen hPs
    obtain ⟨z, hzW', ⟨x, hx, rfl⟩⟩ := hW'_conn.nonempty
    let b : BReg S := ⟨x, hx⟩
    have he1 := hWP_eq s b (hW'_sub hzW').1
    have he2 := hWP_eq t b (hW'_sub hzW').2
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hkr : (k_P s : ℝ) = (k_P t : ℝ) := mul_left_cancel₀ h2pi (by linarith)
    exact_mod_cast hkr
  have hk_const : k_P 0 = k_P 1 := by
    let S0 : Set unitInterval := {s : unitInterval | k_P s = k_P 0}
    have hS0_o : IsOpen S0 := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      refine mem_of_superset (((hWP_o t).preimage P.continuous).mem_nhds (hWP_mem t)) fun s hs => ?_
      exact (hk_loc_const t s hs).trans ht
    have hS0_cl : IsClosed S0 := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      refine mem_of_superset (((hWP_o t).preimage P.continuous).mem_nhds (hWP_mem t)) fun s hs heq => ?_
      exact ht ((hk_loc_const t s hs).symm.trans heq)
    have hS0_univ : S0 = Set.univ :=
      (isClopen_iff.mp ⟨hS0_cl, hS0_o⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, rfl⟩)
    have h1 : (1 : unitInterval) ∈ S0 := by rw [hS0_univ]; trivial
    exact h1.symm
  let k_star : ℤ := k_P 0
  -- Step 10: Construct the 4 outer-edge lifts of `G := Φ ∘ Rmap` on `[0, δ₀] × [-δ₀, δ₀]`
  let G : Plane → ℂ := fun p => Φ (Rmap p)
  have hrect_H : ∀ p : Plane, p.1 ∈ Set.Icc 0 δ₀ → p.2 ∈ Set.Icc (-δ₀) δ₀ → p ∈ HalfDisk C.δ :=
    fun p hp1 hp2 => ⟨hp1.1, by linarith [hp1.2, C.δ_pos],
      abs_lt.mpr ⟨by linarith [hp2.1, C.δ_pos], by linarith [hp2.2, C.δ_pos]⟩⟩
  -- Helper: any `p ∈ HalfDisk C.δ` with `p.1 > 0` lifts to `BReg S`
  let mkReg : ∀ p : Plane, 0 < p.1 → p.1 < C.δ → |p.2| < C.δ → BReg S :=
    fun p hp0 hp1 hp2 =>
      ⟨qInt S (C.sliceMap (p.1, 0, p.2)), by
        have hpH : p ∈ HalfDisk C.δ := ⟨hp0.le, hp1, hp2⟩
        have h := (hRmap_reg_iff p hpH).mpr hp0
        obtain ⟨x, hx, hxe⟩ := h
        rwa [(inclIntToAll_isOpenEmbedding S).injective hxe] at hx⟩
  -- Helper: on the 3 outer edges (`p.1 = δ₀` or `|p.2| = δ₀`), `Rmap p ∉ U_in`, so `G p = Ψ (Rmap p)`
  have hG_eq_Ψ_outer : ∀ p : Plane, p.1 ∈ Set.Icc 0 δ₀ → p.2 ∈ Set.Icc (-δ₀) δ₀ →
      (p.1 = δ₀ ∨ |p.2| = δ₀) → G p = Ψ (Rmap p) := fun p hp1 hp2 hout => by
    have hnotU : Rmap p ∉ U_in := by
      rintro ⟨p', hp', hpeq⟩
      have heq := hRmap_inj (hBoxIn_sub_H ⟨hp'.1, hp'.2.1.le, hp'.2.2.le⟩) (hrect_H p hp1 hp2) hpeq
      rcases hout with h1 | h2
      · have := congrArg Prod.fst heq; linarith [hp'.2.1]
      · have := congrArg Prod.snd heq; rw [← this] at h2; linarith [hp'.2.2]
    exact (hΨ_outside_Uin (Rmap p) hnotU).symm
  -- Edge R: `s ↦ (δ₀, (2s - 1) δ₀)`
  let bR : unitInterval → BReg S := fun s =>
    mkReg (δ₀, (2 * (s : ℝ) - 1) * δ₀) hδ0_pos (by linarith [C.δ_pos])
      (abs_lt.mpr ⟨by nlinarith [s.2.1, s.2.2, C.δ_pos], by nlinarith [s.2.1, s.2.2, C.δ_pos]⟩)
  let θR : unitInterval → ℝ := fun s => Θ (bR s)
  have hbR_cont : Continuous bR := by
    refine Continuous.subtype_mk ?_ _
    have hmap : Continuous (fun s : unitInterval => (δ₀, (0 : ℝ), (2 * (s : ℝ) - 1) * δ₀)) :=
      continuous_const.prodMk (continuous_const.prodMk
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
    exact (sliceIntAction S).continuous_proj.comp
      (C.sliceMap_smooth.continuousOn.comp_continuous hmap fun s =>
        ⟨by simp [sq_lt_sq₀ hδ0_pos.le C.δ_pos.le]; linarith [C.δ_pos],
         abs_lt.mpr ⟨by nlinarith [s.2.1, s.2.2, C.δ_pos], by nlinarith [s.2.1, s.2.2, C.δ_pos]⟩⟩)
  have hθR_cont : Continuous θR := hΘ_cont.comp hbR_cont
  have hθR_lift : ∀ s : unitInterval,
      G (δ₀, (2 * (s : ℝ) - 1) * δ₀) = Complex.exp ((θR s : ℂ) * Complex.I) := fun s => by
    rw [hG_eq_Ψ_outer _ ⟨hδ0_pos.le, le_rfl⟩
      ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩ (Or.inl rfl)]
    exact hΘ_lift (bR s)
  -- Edge B: `s ↦ (s * δ₀, -δ₀)`
  let mkB : ∀ s : unitInterval, 0 < (s : ℝ) → BReg S := fun s hs =>
    mkReg ((s : ℝ) * δ₀, -δ₀) (mul_pos hs hδ0_pos) (by nlinarith [unitInterval.le_one s, C.δ_pos])
      (by rw [abs_neg, abs_of_pos hδ0_pos]; linarith [C.δ_pos])
  let θB : unitInterval → ℝ := fun s =>
    if hs : 0 < (s : ℝ) then Θ (mkB s hs) else 2 * Real.pi * (k_star : ℝ)
  have hθB_0 : θB 0 = 2 * Real.pi * (k_star : ℝ) := by simp [θB]
  have hθB_1 : θB 1 = θR 0 := by
    have h1 : (0 : ℝ) < ((1 : unitInterval) : ℝ) := by simp
    dsimp only [θB, θR]
    rw [dite_eq_left h1]
    congr 1; apply Subtype.ext; simp [mkB, mkReg, bR]
  have hθB_cont : Continuous θB := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : 0 < (s : ℝ)
    · have hopen : IsOpen {t : unitInterval | 0 < (t : ℝ)} := isOpen_lt continuous_const continuous_subtype_val
      have hreg_cont : Continuous (fun t : unitInterval => qInt S (C.sliceMap ((t : ℝ) * δ₀, 0, -δ₀))) := by
        have hmap : Continuous (fun t : unitInterval => ((t : ℝ) * δ₀, (0 : ℝ), -δ₀)) :=
          (continuous_subtype_val.mul continuous_const).prodMk (continuous_const.prodMk continuous_const)
        exact (sliceIntAction S).continuous_proj.comp
          (C.sliceMap_smooth.continuousOn.comp_continuous hmap fun t =>
            ⟨by simp [sq_lt_sq₀ (mul_nonneg (unitInterval.nonneg t) hδ0_pos.le) C.δ_pos.le]
                nlinarith [unitInterval.le_one t, C.δ_pos],
             by rw [abs_neg, abs_of_pos hδ0_pos]; linarith [C.δ_pos]⟩)
      have hsub_cont : ContinuousAt (fun t : unitInterval =>
          Θ (if ht : 0 < (t : ℝ) then mkB t ht else bR 0)) s := by
        refine hΘ_cont.continuousAt.comp ?_
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        refine hreg_cont.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hs] with t ht
        simp only [Function.comp_apply, dite_eq_left ht, mkB, mkReg]
      exact hsub_cont.congr (by
        filter_upwards [hopen.mem_nhds hs] with t ht
        simp only [θB, dite_eq_left ht])
    · have hs0 : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs) (unitInterval.nonneg s))
      subst hs0
      let curB : unitInterval → BAll S := fun t => Rmap ((t : ℝ) * δ₀, -δ₀)
      have hcurB_cont : Continuous curB :=
        hRmap_cont.comp_continuous ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
          fun t => ⟨mul_nonneg (unitInterval.nonneg t) hδ0_pos.le, by nlinarith [unitInterval.le_one t, C.δ_pos],
            by rw [abs_neg, abs_of_pos hδ0_pos]; linarith [C.δ_pos]⟩
      have hcurB_0 : curB 0 = P 0 := by simp [curB, Rmap, P.source]
      have hnhds : curB ⁻¹' W_P 0 ∈ 𝓝 (0 : unitInterval) :=
        ((hWP_o 0).preimage hcurB_cont).mem_nhds (by rw [Set.mem_preimage, hcurB_0]; exact hWP_mem 0)
      have hΨ0 : Ψ (curB 0) = 1 := by
        rw [hcurB_0, hΨ_outside_Uin (P 0) (fun h => by
          obtain ⟨p, hp, hpeq⟩ := h
          exact (hP_bdy_out 0).2 ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, hpeq⟩),
          hΦ_bdy (P 0) (hP_bdy_out 0).1]
      have hloc_c : ContinuousAt (fun t : unitInterval =>
          2 * Real.pi * (k_star : ℝ) + Complex.arg (Ψ (curB t))) 0 := by
        have hslit : Ψ (curB 0) ∈ Complex.slitPlane := by rw [hΨ0]; exact Complex.one_mem_slitPlane
        have hΨcur : ContinuousAt (fun t : unitInterval => Ψ (curB t)) 0 :=
          (hΨ_cont.comp hcurB_cont).continuousAt
        exact continuousAt_const.add
          ((Complex.continuousAt_arg hslit).comp (f := fun t : unitInterval => Ψ (curB t)) hΨcur)
      refine hloc_c.congr ?_
      filter_upwards [hnhds] with t ht
      by_cases ht0 : 0 < (t : ℝ)
      · dsimp only [θB]; rw [dite_eq_left ht0]
        exact (hWP_eq 0 (mkB t ht0) ht).symm
      · have hte : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht0) (unitInterval.nonneg t))
        subst hte
        simp [θB, hΨ0]
  have hθB_lift : ∀ s : unitInterval,
      G ((s : ℝ) * δ₀, -δ₀) = Complex.exp ((θB s : ℂ) * Complex.I) := fun s => by
    by_cases hs : 0 < (s : ℝ)
    · rw [hG_eq_Ψ_outer _ ⟨mul_nonneg (unitInterval.nonneg s) hδ0_pos.le, by nlinarith [unitInterval.le_one s]⟩
        ⟨le_rfl, by linarith⟩ (Or.inr (by rw [abs_neg, abs_of_pos hδ0_pos]))]
      dsimp only [θB]; rw [dite_eq_left hs]
      exact hΘ_lift (mkB s hs)
    · have hs0 : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs) (unitInterval.nonneg s))
      subst hs0
      have hG0 : G (0, -δ₀) = 1 := by
        refine hΦ_bdy (Rmap (0, -δ₀)) ?_
        dsimp only [Rmap]; rw [← P.source]; exact (hP_bdy_out 0).1
      simp only [Set.Icc.coe_zero, zero_mul, hG0, hθB_0]
      symm
      have h : ((2 * Real.pi * (k_star : ℝ) : ℝ) : ℂ) * Complex.I =
          (k_star : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
  -- Edge T: `s ↦ ((1 - s) * δ₀, δ₀)`
  let mkT : ∀ s : unitInterval, (s : ℝ) < 1 → BReg S := fun s hs =>
    mkReg ((1 - (s : ℝ)) * δ₀, δ₀) (mul_pos (sub_pos.mpr hs) hδ0_pos)
      (by nlinarith [unitInterval.nonneg s, C.δ_pos]) (by rw [abs_of_pos hδ0_pos]; linarith [C.δ_pos])
  let θT : unitInterval → ℝ := fun s =>
    if hs : (s : ℝ) < 1 then Θ (mkT s hs) else 2 * Real.pi * (k_star : ℝ)
  have hθT_0 : θT 0 = θR 1 := by
    have h0 : ((0 : unitInterval) : ℝ) < 1 := by simp
    dsimp only [θT, θR]
    rw [dite_eq_left h0]
    congr 1; apply Subtype.ext; simp [mkT, mkReg, bR]; ring_nf
  have hθT_1 : θT 1 = 2 * Real.pi * (k_star : ℝ) := by simp [θT]
  have hθT_cont : Continuous θT := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : (s : ℝ) < 1
    · have hopen : IsOpen {t : unitInterval | (t : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
      have hreg_cont : Continuous (fun t : unitInterval => qInt S (C.sliceMap ((1 - (t : ℝ)) * δ₀, 0, δ₀))) := by
        have hmap : Continuous (fun t : unitInterval => ((1 - (t : ℝ)) * δ₀, (0 : ℝ), δ₀)) :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
            (continuous_const.prodMk continuous_const)
        exact (sliceIntAction S).continuous_proj.comp
          (C.sliceMap_smooth.continuousOn.comp_continuous hmap fun t =>
            ⟨by simp [sq_lt_sq₀ (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) hδ0_pos.le) C.δ_pos.le]
                nlinarith [unitInterval.nonneg t, C.δ_pos],
             by rw [abs_of_pos hδ0_pos]; linarith [C.δ_pos]⟩)
      have hsub_cont : ContinuousAt (fun t : unitInterval =>
          Θ (if ht : (t : ℝ) < 1 then mkT t ht else bR 1)) s := by
        refine hΘ_cont.continuousAt.comp ?_
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        refine hreg_cont.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hs] with t ht
        simp only [Function.comp_apply, dite_eq_left ht, mkT, mkReg]
      exact hsub_cont.congr (by
        filter_upwards [hopen.mem_nhds hs] with t ht
        simp only [θT, dite_eq_left ht])
    · have hs1 : s = 1 := Subtype.ext (le_antisymm (unitInterval.le_one s) (le_of_not_gt hs))
      subst hs1
      let curT : unitInterval → BAll S := fun t => Rmap ((1 - (t : ℝ)) * δ₀, δ₀)
      have hcurT_cont : Continuous curT :=
        hRmap_cont.comp_continuous
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk continuous_const)
          fun t => ⟨mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) hδ0_pos.le,
            by nlinarith [unitInterval.nonneg t, C.δ_pos],
            by rw [abs_of_pos hδ0_pos]; linarith [C.δ_pos]⟩
      have hcurT_1 : curT 1 = P 1 := by simp [curT, Rmap, P.target]
      have hnhds : curT ⁻¹' W_P 1 ∈ 𝓝 (1 : unitInterval) :=
        ((hWP_o 1).preimage hcurT_cont).mem_nhds (by rw [Set.mem_preimage, hcurT_1]; exact hWP_mem 1)
      have hΨ1 : Ψ (curT 1) = 1 := by
        rw [hcurT_1, hΨ_outside_Uin (P 1) (fun h => by
          obtain ⟨p, hp, hpeq⟩ := h
          exact (hP_bdy_out 1).2 ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, hpeq⟩),
          hΦ_bdy (P 1) (hP_bdy_out 1).1]
      have hloc_c : ContinuousAt (fun t : unitInterval =>
          2 * Real.pi * (k_star : ℝ) + Complex.arg (Ψ (curT t))) 1 := by
        have hslit : Ψ (curT 1) ∈ Complex.slitPlane := by rw [hΨ1]; exact Complex.one_mem_slitPlane
        have hΨcur : ContinuousAt (fun t : unitInterval => Ψ (curT t)) 1 :=
          (hΨ_cont.comp hcurT_cont).continuousAt
        exact continuousAt_const.add
          ((Complex.continuousAt_arg hslit).comp (f := fun t : unitInterval => Ψ (curT t)) hΨcur)
      refine hloc_c.congr ?_
      filter_upwards [hnhds] with t ht
      by_cases ht1 : (t : ℝ) < 1
      · dsimp only [θT]; rw [dite_eq_left ht1]
        have h := hWP_eq 1 (mkT t ht1) ht
        rw [← hk_const] at h
        exact h.symm
      · have hte : t = 1 := Subtype.ext (le_antisymm (unitInterval.le_one t) (le_of_not_gt ht1))
        subst hte
        simp [θT, hΨ1]
  have hθT_lift : ∀ s : unitInterval,
      G ((1 - (s : ℝ)) * δ₀, δ₀) = Complex.exp ((θT s : ℂ) * Complex.I) := fun s => by
    by_cases hs : (s : ℝ) < 1
    · rw [hG_eq_Ψ_outer _ ⟨mul_nonneg (sub_nonneg.mpr (unitInterval.le_one s)) hδ0_pos.le,
          by nlinarith [unitInterval.nonneg s]⟩
        ⟨by linarith, le_rfl⟩ (Or.inr (abs_of_pos hδ0_pos))]
      dsimp only [θT]; rw [dite_eq_left hs]
      exact hΘ_lift (mkT s hs)
    · have hs1 : s = 1 := Subtype.ext (le_antisymm (unitInterval.le_one s) (le_of_not_gt hs))
      subst hs1
      have hG1 : G (0, δ₀) = 1 := by
        refine hΦ_bdy (Rmap (0, δ₀)) ?_
        dsimp only [Rmap]; rw [← P.target]; exact (hP_bdy_out 1).1
      simp only [Set.Icc.coe_one, sub_self, zero_mul, hG1, hθT_1]
      symm
      have h : ((2 * Real.pi * (k_star : ℝ) : ℝ) : ℂ) * Complex.I =
          (k_star : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
  -- Edge L: `s ↦ (0, (1 - 2s) δ₀)` (constant `1`, lift `θL = 0`)
  let θL : unitInterval → ℝ := fun _ => 0
  have hθL_lift : ∀ s : unitInterval,
      G (0, (1 - 2 * (s : ℝ)) * δ₀) = Complex.exp ((θL s : ℂ) * Complex.I) := fun s => by
    have hpH : ((0 : ℝ), (1 - 2 * (s : ℝ)) * δ₀) ∈ HalfDisk C.δ :=
      hrect_H _ ⟨le_rfl, hδ0_pos.le⟩ ⟨by nlinarith [unitInterval.le_one s], by nlinarith [unitInterval.nonneg s]⟩
    have hbdy : Rmap (0, (1 - 2 * (s : ℝ)) * δ₀) ∈ BAllBdySet S := fun hreg => by
      have := (hRmap_reg_iff _ hpH).mp hreg; linarith
    dsimp only [G, θL]
    rw [hΦ_bdy _ hbdy]; simp
  refine ⟨θB, θR, θT, θL, hθB_cont, hθR_cont, hθT_cont, continuous_const,
    hθB_lift, hθR_lift, hθT_lift, hθL_lift, ?_⟩
  rw [hθB_0, hθB_1, hθT_0, hθT_1]
  dsimp only [θL]; ring

/-- **Boundary Cut-Point Theorem:** no continuous path inside the boundary `BAllBdySet S`
missing an open axis point `q₀` can connect the negative-`z` side `C.sliceMap (0, 0, z₁)`
(`-C.δ < z₁ < 0`) to the positive-`z` side `C.sliceMap (0, 0, z₂)` (`0 < z₂ < C.δ`). -/
theorem no_boundary_path_connecting_sides {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {z₁ z₂ : ℝ} (hz₁_gt : -C.δ < z₁) (hz₁_neg : z₁ < 0)
    (hz₂_pos : 0 < z₂) (hz₂_lt : z₂ < C.δ)
    (γ : unitInterval → BAll S) (hγ_cont : Continuous γ)
    (hγ_bdy : ∀ t : unitInterval, γ t ∈ BAllBdySet S)
    (hγ_miss : ∀ t : unitInterval, γ t ≠ inclIntToAll S (qInt S q₀))
    (hγ0 : γ 0 = inclIntToAll S (qInt S (C.sliceMap (0, 0, z₁))))
    (hγ1 : γ 1 = inclIntToAll S (qInt S (C.sliceMap (0, 0, z₂)))) :
    False := by
  classical
  -- Step 1: Open embedding `Rmap : HalfDisk C.δ ↪ BAll S`
  let Rmap : Plane → BAll S := fun p => inclIntToAll S (qInt S (C.sliceMap (p.1, 0, p.2)))
  have hRmap_eq_emb : ∀ p : HalfDisk C.δ,
      Rmap p.1 = inclIntToAll S (C.quotHomeo.symm p).1 := fun _ => rfl
  have hRmap_inj : Set.InjOn Rmap (HalfDisk C.δ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (inclIntToAll_isOpenEmbedding S).injective heq
    have h2 : C.quotHomeo.symm ⟨p₁, hp₁⟩ = C.quotHomeo.symm ⟨p₂, hp₂⟩ := Subtype.ext h1
    exact congrArg Subtype.val (C.quotHomeo.symm.injective h2)
  have hRmap_cont : ContinuousOn Rmap (HalfDisk C.δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (inclIntToAll_isOpenEmbedding S).continuous.comp
      (continuous_subtype_val.comp C.quotHomeo.symm.continuous)
  have hRmap_reg_iff : ∀ p ∈ HalfDisk C.δ, Rmap p ∈ BAllRegSet S ↔ 0 < p.1 := fun p hp => by
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hxeq : x = (C.quotHomeo.symm ⟨p, hp⟩).1 := (inclIntToAll_isOpenEmbedding S).injective hxe
      rw [hxeq] at hx
      have h := (C.quotHomeo_mem_BRegSet_iff (C.quotHomeo.symm ⟨p, hp⟩)).mp hx
      simpa [C.quotHomeo.apply_symm_apply] using h
    · intro hpos
      refine ⟨(C.quotHomeo.symm ⟨p, hp⟩).1, ?_, rfl⟩
      rw [C.quotHomeo_mem_BRegSet_iff, C.quotHomeo.apply_symm_apply]
      exact hpos
  have hRmap_0 : Rmap (0, 0) = inclIntToAll S (qInt S q₀) := by
    dsimp only [Rmap]; rw [C.sliceMap_zero]
  -- Step 2: Choose `δ₀` so `[0, δ₀] × [-δ₀, δ₀]` maps disjointly from compact `Set.range γ`
  have hγ_closed : IsClosed (Set.range γ) := (isCompact_range hγ_cont).isClosed
  have h0_not_γ : Rmap (0, 0) ∉ Set.range γ := by
    rintro ⟨t, ht⟩; exact hγ_miss t (ht.trans hRmap_0)
  -- Extract `δ₀` cleanly via `V`
  have hex_δ0 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < C.δ / 2 ∧ δ₀ < -z₁ ∧ δ₀ < z₂ ∧
      ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ δ₀ → |p.2| ≤ δ₀ → Rmap p ∉ Set.range γ := by
    have h1 : IsOpen (C.quotHomeo.symm ⁻¹' (Subtype.val ⁻¹' (inclIntToAll S ⁻¹' (Set.range γ)ᶜ))) :=
      ((hγ_closed.isOpen_compl.preimage (inclIntToAll_isOpenEmbedding S).continuous).preimage
        continuous_subtype_val).preimage C.quotHomeo.symm.continuous
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp h1
    have h0V : ((0 : ℝ), (0 : ℝ)) ∈ V := by
      have hmem : (⟨(0, 0), ⟨le_rfl, C.δ_pos, by simp [C.δ_pos]⟩⟩ : HalfDisk C.δ) ∈
          C.quotHomeo.symm ⁻¹' (Subtype.val ⁻¹' (inclIntToAll S ⁻¹' (Set.range γ)ᶜ)) := h0_not_γ
      rw [← hVeq] at hmem; exact hmem
    obtain ⟨rV, hrV_pos, hrV_sub⟩ := Metric.isOpen_iff.mp hVo _ h0V
    let δ₀ : ℝ := min (min (rV / 2) (C.δ / 4)) (min ((-z₁) / 2) (z₂ / 2))
    have hδ0_pos : 0 < δ₀ :=
      lt_min (lt_min (half_pos hrV_pos) (by linarith [C.δ_pos]))
        (lt_min (by linarith) (by linarith))
    have hδ0_rV : δ₀ < rV := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have hδ0_δ : δ₀ < C.δ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [C.δ_pos])
    have hδ0_z1 : δ₀ < -z₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hδ0_z2 : δ₀ < z₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    refine ⟨δ₀, hδ0_pos, hδ0_δ, hδ0_z1, hδ0_z2, fun p hp0 hp1 hp2 => ?_⟩
    have hpH : p ∈ HalfDisk C.δ := ⟨hp0, by linarith [C.δ_pos], by linarith [C.δ_pos]⟩
    have hpV : p ∈ V := hrV_sub (by
      change dist p (0 : Plane) < rV
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (by rw [Real.norm_of_nonneg hp0]; linarith) (by rw [Real.norm_eq_abs]; linarith))
    have hp_in : (⟨p, hpH⟩ : HalfDisk C.δ) ∈ Subtype.val ⁻¹' V := hpV
    rw [hVeq] at hp_in; exact hp_in
  obtain ⟨δ₀, hδ0_pos, hδ0_δ, hδ0_z1, hδ0_z2, hR_miss_γ⟩ := hex_δ0
  let a : ℝ := 3 * δ₀ / 4
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_gt : δ₀ / 2 < a := by dsimp only [a]; linarith
  have ha_lt : a < δ₀ := by dsimp only [a]; linarith
  let BoxIn : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 ≤ a ∧ |p.2| ≤ a}
  let BoxInOpen : Set Plane := {p : Plane | 0 ≤ p.1 ∧ p.1 < a ∧ |p.2| < a}
  have hBoxIn_sub_H : BoxIn ⊆ HalfDisk C.δ := fun p hp => by
    dsimp only [BoxIn] at hp
    exact ⟨hp.1, by linarith [hp.2.1, C.δ_pos], by linarith [hp.2.2, C.δ_pos]⟩
  have hBoxIn_comp : IsCompact BoxIn := by
    have heq : BoxIn = Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-a) a := by
      ext p; simp only [BoxIn, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]; tauto
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  let R_in : Set (BAll S) := Rmap '' BoxIn
  have hRin_comp : IsCompact R_in :=
    hBoxIn_comp.image_of_continuousOn (hRmap_cont.mono hBoxIn_sub_H)
  have hRin_closed : IsClosed R_in := hRin_comp.isClosed
  let U_in : Set (BAll S) := Rmap '' BoxInOpen
  have hUin_open : IsOpen U_in := by
    let Q_in : Set (HalfDisk C.δ) := Subtype.val ⁻¹' {p : Plane | p.1 < a ∧ |p.2| < a}
    have hQin_o : IsOpen Q_in :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_subtype_val
    have heq : U_in = inclIntToAll S '' (Subtype.val '' (C.quotHomeo.symm '' Q_in)) := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩
        have hpH : p ∈ HalfDisk C.δ := hBoxIn_sub_H ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
        exact ⟨_, ⟨_, ⟨⟨p, hpH⟩, ⟨hp.2.1, hp.2.2⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        exact ⟨p.1, ⟨p.2.1, hp.1, hp.2⟩, rfl⟩
    rw [heq]
    exact (inclIntToAll_isOpenEmbedding S).isOpenMap _
      (C.isOpen_quotTube.isOpenMap_subtype_val _ (C.quotHomeo.symm.isOpenMap _ hQin_o))
  -- Step 3: Build path `P : Path (Rmap (0, -δ₀)) (Rmap (0, δ₀))` inside `BAllBdySet S \ R_in`
  let σ_L : Path (Rmap (0, -δ₀)) (Rmap (0, z₁)) :=
    { toFun := fun t => Rmap (0, -δ₀ + (t : ℝ) * (z₁ + δ₀))
      continuous_toFun := hRmap_cont.comp_continuous
        (continuous_const.prodMk (continuous_const.add (continuous_subtype_val.mul continuous_const)))
        fun t => ⟨le_rfl, C.δ_pos, by
          rw [abs_lt]
          have h1 : z₁ ≤ -δ₀ + (t : ℝ) * (z₁ + δ₀) := by nlinarith [t.2.1, t.2.2]
          have h2 : -δ₀ + (t : ℝ) * (z₁ + δ₀) ≤ -δ₀ := by nlinarith [t.2.1, t.2.2]
          exact ⟨by linarith, by linarith [C.δ_pos]⟩⟩
      source' := by simp
      target' := by simp }
  let σ_R : Path (Rmap (0, z₂)) (Rmap (0, δ₀)) :=
    { toFun := fun t => Rmap (0, z₂ + (t : ℝ) * (δ₀ - z₂))
      continuous_toFun := hRmap_cont.comp_continuous
        (continuous_const.prodMk (continuous_const.add (continuous_subtype_val.mul continuous_const)))
        fun t => ⟨le_rfl, C.δ_pos, by
          rw [abs_lt]
          have h1 : δ₀ ≤ z₂ + (t : ℝ) * (δ₀ - z₂) := by nlinarith [t.2.1, t.2.2]
          have h2 : z₂ + (t : ℝ) * (δ₀ - z₂) ≤ z₂ := by nlinarith [t.2.1, t.2.2]
          exact ⟨by linarith [C.δ_pos], by linarith⟩⟩
      source' := by simp
      target' := by simp }
  let γ_path : Path (Rmap (0, z₁)) (Rmap (0, z₂)) :=
    { toFun := γ, continuous_toFun := hγ_cont, source' := hγ0, target' := hγ1 }
  let P : Path (Rmap (0, -δ₀)) (Rmap (0, δ₀)) := (σ_L.trans γ_path).trans σ_R
  have hP_bdy_out : ∀ t : unitInterval, P t ∈ BAllBdySet S ∧ P t ∉ R_in := by
    have hσL_ok : ∀ t : unitInterval, σ_L t ∈ BAllBdySet S ∧ σ_L t ∉ R_in := fun t => by
      let z := -δ₀ + (t : ℝ) * (z₁ + δ₀)
      have hz_le : z ≤ -δ₀ := by dsimp only [z]; nlinarith [t.2.1, t.2.2]
      have hz_ge : z₁ ≤ z := by dsimp only [z]; nlinarith [t.2.1, t.2.2]
      have hpH : ((0 : ℝ), z) ∈ HalfDisk C.δ :=
        ⟨le_rfl, C.δ_pos, abs_lt.mpr ⟨by linarith, by linarith [C.δ_pos]⟩⟩
      refine ⟨?_, ?_⟩
      · intro hreg; have := (hRmap_reg_iff (0, z) hpH).mp hreg; linarith
      · rintro ⟨p, hp, hpeq⟩
        have hEq := hRmap_inj (hBoxIn_sub_H hp) hpH hpeq
        have hp2 : p.2 = z := congrArg Prod.snd hEq
        have := (abs_le.mp hp.2.2).1; linarith
    have hσR_ok : ∀ t : unitInterval, σ_R t ∈ BAllBdySet S ∧ σ_R t ∉ R_in := fun t => by
      let z := z₂ + (t : ℝ) * (δ₀ - z₂)
      have hz_ge : δ₀ ≤ z := by dsimp only [z]; nlinarith [t.2.1, t.2.2]
      have hz_le : z ≤ z₂ := by dsimp only [z]; nlinarith [t.2.1, t.2.2]
      have hpH : ((0 : ℝ), z) ∈ HalfDisk C.δ :=
        ⟨le_rfl, C.δ_pos, abs_lt.mpr ⟨by linarith [C.δ_pos], by linarith⟩⟩
      refine ⟨?_, ?_⟩
      · intro hreg; have := (hRmap_reg_iff (0, z) hpH).mp hreg; linarith
      · rintro ⟨p, hp, hpeq⟩
        have hEq := hRmap_inj (hBoxIn_sub_H hp) hpH hpeq
        have hp2 : p.2 = z := congrArg Prod.snd hEq
        have := (abs_le.mp hp.2.2).2; linarith
    have hγ_ok : ∀ t : unitInterval, γ_path t ∈ BAllBdySet S ∧ γ_path t ∉ R_in := fun t =>
      ⟨hγ_bdy t, by
        rintro ⟨p, hp, hpeq⟩
        exact hR_miss_γ p hp.1 (hp.2.1.trans ha_lt.le) (hp.2.2.trans ha_lt.le) ⟨t, hpeq.symm⟩⟩
    intro t
    change ((σ_L.trans γ_path).trans σ_R) t ∈ BAllBdySet S ∧ ((σ_L.trans γ_path).trans σ_R) t ∉ R_in
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · exact hσL_ok _
      · exact hγ_ok _
    · exact hσR_ok _
  -- Step 4: Global monopole `Φ` centered at `b_* = Rmap (δ₀ / 2, 0)`
  have hstar_reg : C.sliceMap (δ₀ / 2, 0, 0) ∈ sliceIntReg S := by
    change S.sliceMarking.map (C.sliceMap (δ₀ / 2, 0, 0)) ∈ regularExterior S
    rw [C.sliceMap_regular_iff (δ₀ / 2, 0, 0)
      (by simp [sq_lt_sq₀ (half_pos hδ0_pos).le C.δ_pos.le]; linarith [C.δ_pos])
      (by simp [C.δ_pos])]
    exact Or.inl (half_pos hδ0_pos).ne'
  obtain ⟨C_star⟩ := regularSliceChart_exists S hstar_reg
  have hm1 : C_star.m = 1 := regularSliceChart_m_eq_one C_star
  obtain ⟨Φ, r_k, hrk_pos, hrk_lt, hΦ_cont, hΦ_norm, hΦ_near, hΦ_bdy⟩ :=
    exists_global_monopole_BAll C_star
  let b_star : BAll S := inclIntToAll S (qInt S (C.sliceMap (δ₀ / 2, 0, 0)))
  have hbstar_eq : b_star = Rmap (δ₀ / 2, 0) := rfl
  -- Step 5: Algebraic retraction `ret` of `BoxIn = [0, a] × [-a, a]` onto its 3 outer sides
  let lam : Plane → ℝ := fun p => max ((p.1 + a) / (2 * a)) (|p.2| / a)
  let ret : Plane → Plane := fun p => (-a + (p.1 + a) / lam p, p.2 / lam p)
  have hlam_cont : Continuous lam :=
    ((continuous_fst.add continuous_const).div_const (2 * a)).max (continuous_snd.abs.div_const a)
  have hlam_bounds : ∀ p ∈ BoxIn, (1 : ℝ) / 2 ≤ lam p ∧ lam p ≤ 1 := fun p hp => by
    dsimp only [lam]
    refine ⟨le_trans ?_ (le_max_left _ _), max_le ?_ ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [hp.1]
    · rw [div_le_one (by linarith)]; linarith [hp.2.1]
    · rw [div_le_one ha_pos]; exact hp.2.2
  have hret_cont : ContinuousOn ret BoxIn := by
    refine (continuousOn_const.add ((continuous_fst.add continuous_const).continuousOn.div
      hlam_cont.continuousOn fun p hp => by linarith [(hlam_bounds p hp).1])).prodMk
      (continuous_snd.continuousOn.div hlam_cont.continuousOn fun p hp => by
        linarith [(hlam_bounds p hp).1])
  have hret_in_BoxIn : ∀ p ∈ BoxIn, ret p ∈ BoxIn := fun p hp => by
    have hlb := hlam_bounds p hp
    have hl_pos : 0 < lam p := by linarith [hlb.1]
    have hl_ge1 : (p.1 + a) / (2 * a) ≤ lam p := le_max_left _ _
    have hl_ge2 : |p.2| / a ≤ lam p := le_max_right _ _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ret]
      have h1 : p.1 + a ≤ (p.1 + a) / lam p := by
        rw [le_div_iff₀ hl_pos]; nlinarith [hp.1, ha_pos]
      linarith [hp.1]
    · dsimp only [ret]
      have h1 : (p.1 + a) / lam p ≤ 2 * a := by
        rw [div_le_iff₀ hl_pos]
        have := mul_le_mul_of_nonneg_right hl_ge1 (by linarith : 0 ≤ 2 * a)
        rw [div_mul_cancel₀ _ (by linarith)] at this; linarith
      linarith
    · dsimp only [ret]
      rw [abs_div, abs_of_pos hl_pos, div_le_iff₀ hl_pos]
      have := mul_le_mul_of_nonneg_right hl_ge2 ha_pos.le
      rw [div_mul_cancel₀ _ ha_pos.ne'] at this; linarith
  have hret_avoid : ∀ p ∈ BoxIn, ret p ≠ (δ₀ / 2, 0) := fun p hp hEq => by
    have hlb := hlam_bounds p hp
    have hl_pos : 0 < lam p := by linarith [hlb.1]
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only [ret] at h1 h2
    have hp2 : p.2 = 0 := (div_eq_zero_iff.mp h2).resolve_right hl_pos.ne'
    have hlam_eq : lam p = (p.1 + a) / (2 * a) := by
      dsimp only [lam]; rw [hp2, abs_zero, zero_div]
      exact max_eq_left (div_nonneg (by linarith [hp.1]) (by linarith))
    rw [hlam_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by linarith [hp.1] : p.1 + a ≠ 0)] at h1
    linarith
  have hret_bdy_id : ∀ p ∈ BoxIn, p ∉ BoxInOpen → ret p = p := fun p hp hnot => by
    have hlam1 : lam p = 1 := by
      apply le_antisymm (hlam_bounds p hp).2
      have hcases : p.1 = a ∨ |p.2| = a := by
        by_contra h; push Not at h
        exact hnot ⟨hp.1, lt_of_le_of_ne hp.2.1 h.1, lt_of_le_of_ne hp.2.2 h.2⟩
      rcases hcases with h1 | h2
      · refine le_trans ?_ (le_max_left _ _); rw [h1]; field_simp [ha_pos.ne']; linarith
      · refine le_trans ?_ (le_max_right _ _); rw [h2, div_self ha_pos.ne']
    dsimp only [ret]; rw [hlam1, div_one, div_one]; ext <;> ring
  -- Step 6: Glue `Ψ : BAll S → ℂ` continuously across `R_in` and `U_inᶜ` (unit-norm everywhere!)
  let Ψ : BAll S → ℂ := fun y =>
    if h : ∃ p ∈ BoxIn, Rmap p = y then Φ (Rmap (ret h.choose)) else Φ y
  have hΨ_on_Rin : ∀ p ∈ BoxIn, Ψ (Rmap p) = Φ (Rmap (ret p)) := fun p hp => by
    have hex : ∃ p' ∈ BoxIn, Rmap p' = Rmap p := ⟨p, hp, rfl⟩
    simp only [Ψ, hex, ↓reduceDIte]
    have hp_eq : hex.choose = p :=
      hRmap_inj (hBoxIn_sub_H hex.choose_spec.1) (hBoxIn_sub_H hp) hex.choose_spec.2
    rw [hp_eq]
  have hΨ_outside_Uin : ∀ y : BAll S, y ∉ U_in → Ψ y = Φ y := fun y hy => by
    by_cases hex : ∃ p ∈ BoxIn, Rmap p = y
    · obtain ⟨p, hp, rfl⟩ := hex
      rw [hΨ_on_Rin p hp]
      have hp_not : p ∉ BoxInOpen := fun hpo => hy ⟨p, hpo, rfl⟩
      rw [hret_bdy_id p hp hp_not]
    · simp only [Ψ, hex, ↓reduceDIte]
  have hbstar_in_Uin : b_star ∈ U_in :=
    ⟨(δ₀ / 2, 0), ⟨(half_pos hδ0_pos).le, ha_gt, by simp [ha_pos]⟩, rfl⟩
  have hΨ_norm : ∀ y : BAll S, ‖Ψ y‖ = 1 := fun y => by
    by_cases hy : y ∈ U_in
    · obtain ⟨p, hp, rfl⟩ := hy
      have hpB : p ∈ BoxIn := ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
      rw [hΨ_on_Rin p hpB]
      apply hΦ_norm
      intro heq
      exact hret_avoid p hpB (hRmap_inj (hBoxIn_sub_H (hret_in_BoxIn p hpB))
        (hBoxIn_sub_H ⟨(half_pos hδ0_pos).le, ha_gt.le, by simp [ha_pos.le]⟩) heq)
    · rw [hΨ_outside_Uin y hy]
      exact hΦ_norm y (fun heq => hy (heq ▸ hbstar_in_Uin))
  have hΨ_cont : Continuous Ψ := by
    have hunion : R_in ∪ U_inᶜ = Set.univ := by
      ext y; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hy : y ∈ U_in
      · obtain ⟨p, hp, rfl⟩ := hy; exact Or.inl ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, rfl⟩
      · exact Or.inr hy
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hRin_closed hUin_open.isClosed_compl
    · -- Continuous on `R_in` via `C.quotHomeo`!
      -- Map `R_in → BoxIn` is continuous since `Rmap` restricted to compact `BoxIn` is a homeomorphism onto `R_in`!
      have : CompactSpace BoxIn := isCompact_iff_compactSpace.mp hBoxIn_comp
      let eBox : BoxIn ≃ₜ R_in :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun p : BoxIn => (⟨Rmap p.1, ⟨p.1, p.2, rfl⟩⟩ : R_in))
            ⟨fun a b hab => Subtype.ext (hRmap_inj (hBoxIn_sub_H a.2) (hBoxIn_sub_H b.2) (congrArg Subtype.val hab)),
             fun y => let ⟨p, hp, hpy⟩ := y.2; ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩)
          (Continuous.subtype_mk (hRmap_cont.mono hBoxIn_sub_H |>.comp_continuous continuous_subtype_val fun p => p.2) _)
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun_eq : R_in.domRestrict Ψ = fun y : R_in => Φ (Rmap (ret (eBox.symm y).1)) := by
        funext y
        have hy_eq : Rmap (eBox.symm y).1 = y.1 :=
          congrArg Subtype.val (eBox.apply_symm_apply y)
        change Ψ y.1 = _
        rw [← hy_eq, hΨ_on_Rin _ (eBox.symm y).2]
      rw [hfun_eq]
      have h1 : Continuous (fun y : R_in => Rmap (ret (eBox.symm y).1)) :=
        (hRmap_cont.mono hBoxIn_sub_H).comp_continuous
          (hret_cont.comp_continuous (continuous_subtype_val.comp eBox.symm.continuous)
            fun y => (eBox.symm y).2)
          fun y => hret_in_BoxIn _ (eBox.symm y).2
      exact hΦ_cont.comp_continuous h1 fun y => by
        intro heq
        exact hret_avoid _ (eBox.symm y).2 (hRmap_inj (hBoxIn_sub_H (hret_in_BoxIn _ (eBox.symm y).2))
          (hBoxIn_sub_H ⟨(half_pos hδ0_pos).le, ha_gt.le, by simp [ha_pos.le]⟩) heq)
    · -- Continuous on `U_inᶜ`: agrees with `Φ`!
      refine (hΦ_cont.mono fun y hy => ?_).congr fun y hy => hΨ_outside_Uin y hy
      intro heq; exact hy (heq ▸ hbstar_in_Uin)
  -- Steps 7–10: Construct outer-edge lifts with zero total winding
  let G : Plane → ℂ := fun p => Φ (Rmap p)
  have hrect_H : ∀ p : Plane, p.1 ∈ Set.Icc 0 δ₀ → p.2 ∈ Set.Icc (-δ₀) δ₀ → p ∈ HalfDisk C.δ :=
    fun p hp1 hp2 => ⟨hp1.1, by linarith [hp1.2, C.δ_pos],
      abs_lt.mpr ⟨by linarith [hp2.1, C.δ_pos], by linarith [hp2.2, C.δ_pos]⟩⟩
  have hG_cont : ContinuousOn G {p : Plane | p.1 ∈ Set.Icc 0 δ₀ ∧ p.2 ∈ Set.Icc (-δ₀) δ₀ ∧ p ≠ (δ₀ / 2, 0)} := by
    refine hΦ_cont.comp (hRmap_cont.mono fun p hp => hrect_H p hp.1 hp.2.1) ?_
    rintro p ⟨hp1, hp2, hpne⟩ heq
    exact hpne (hRmap_inj (hrect_H p hp1 hp2)
      (hrect_H (δ₀ / 2, 0) ⟨(half_pos hδ0_pos).le, by linarith⟩ ⟨by linarith, by linarith⟩) heq)
  have hG_norm : ∀ p : Plane, p.1 ∈ Set.Icc 0 δ₀ → p.2 ∈ Set.Icc (-δ₀) δ₀ → p ≠ (δ₀ / 2, 0) → ‖G p‖ = 1 :=
    fun p hp1 hp2 hpne => hΦ_norm (Rmap p) fun heq =>
      hpne (hRmap_inj (hrect_H p hp1 hp2)
        (hrect_H (δ₀ / 2, 0) ⟨(half_pos hδ0_pos).le, by linarith⟩ ⟨by linarith, by linarith⟩) heq)
  obtain ⟨θB, θR, θT, θL, hθB_cont, hθR_cont, hθT_cont, hθL_cont,
      hθB_lift, hθR_lift, hθT_lift, hθL_lift, houter_zero⟩ :=
    cutPoint_outer_winding_zero C hδ0_pos hδ0_δ Φ Ψ hΨ_cont hΨ_norm hΦ_bdy
      hRmap_inj hRmap_cont hRmap_reg_iff hΨ_outside_Uin P hP_bdy_out
  -- Step 11: Small-circle winding contradiction around `(δ₀ / 2, 0)`!
  obtain ⟨ε, θ_in, hε_pos, hε_l, hε_r, hε_v, hθin_cont, hθin_lift, hθin_ne⟩ :=
    cutPoint_small_circle_winding_ne_zero C hδ0_pos hδ0_δ C_star Φ r_k hrk_pos hΦ_near hG_cont
  have hrect_eq := rect_puncture_winding_eq (half_pos hδ0_pos) (by linarith) hδ0_pos
    hε_pos hε_l hε_r hε_v G hG_cont hG_norm hθin_cont hθB_cont hθR_cont hθT_cont hθL_cont
    hθin_lift hθB_lift hθR_lift hθT_lift hθL_lift
  exact hθin_ne (hrect_eq.trans houter_zero)

end CutPointObstruction

/-! ## Section 5: Bounded-Radius Compactness on `S.slice` (`isCompact_slice_le_radius`) -/

section BoundedRadiusCompactness

private theorem continuous_gΦ₂Φ₂ (S : SmoothVacuumBlackHoleExterior) :
    Continuous (fun p : S.M => S.g.form p (S.Φ₂ p) (S.Φ₂ p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact continuousAt_metric_pair S continuousAt_id
    (Φ₂_smooth S).continuous.continuousAt (Φ₂_smooth S).continuous.continuousAt

private theorem gΦ₂Φ₂_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.g.form (S.axialFlow θ₁ θ₂ p) (S.Φ₂ (S.axialFlow θ₁ θ₂ p)) (S.Φ₂ (S.axialFlow θ₁ θ₂ p)) =
    S.g.form p (S.Φ₂ p) (S.Φ₂ p) := by
  rw [← mfderiv_axialFlow_Φ₂ S θ₁ θ₂ p]
  exact S.axial_isom θ₁ θ₂ p (S.Φ₂ p) (S.Φ₂ p)

private theorem endChart_gΦ_sum_lower (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_g : ℝ, S.R_end < R_g ∧
      ∀ x : Coord5, x 0 = 0 → R_g ≤ spatialRadius x →
        spatialRadius x ^ 2 / 2 ≤
          S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) +
          S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) := by
  obtain ⟨C₂, hC₂⟩ := S.endChart_decay 2 2 0
  obtain ⟨C₄, hC₄⟩ := S.endChart_decay 4 4 0
  let C_pos : ℝ := max (|C₂| + |C₄|) 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_g : ℝ := max (S.R_end + 1) (max (Real.sqrt (2 * C_pos) + 1) 1)
  have hRg_end : S.R_end < R_g := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRg_one : 1 ≤ R_g := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRg_sq : 2 * C_pos ≤ R_g ^ 2 := by
    have h1 : Real.sqrt (2 * C_pos) ≤ R_g := by
      have hle : Real.sqrt (2 * C_pos) + 1 ≤ R_g :=
        le_trans (le_max_left (Real.sqrt (2 * C_pos) + 1) 1) (le_max_right (S.R_end + 1) _)
      linarith
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  refine ⟨R_g, hRg_end, fun x hx0 hxr => ?_⟩
  have hr_gt : S.R_end < spatialRadius x := lt_of_lt_of_le hRg_end hxr
  obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
  obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
  set r₁ : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  set r₂ : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
  let x' : Coord5 := ![0, r₁, 0, r₂, 0]
  have hrot_eq : axialRot5 θ₁ θ₂ x = x' := by
    ext i; fin_cases i
    · simpa [axialRot5, x'] using hx0
    · exact congrArg Prod.fst hθ₁
    · exact congrArg Prod.snd hθ₁
    · exact congrArg Prod.fst hθ₂
    · exact congrArg Prod.snd hθ₂
  have hrad_eq : spatialRadius x' = spatialRadius x := by
    rw [← hrot_eq, spatialRadius_axialRot5]
  have hr12_sq : r₁ ^ 2 + r₂ ^ 2 = spatialRadius x ^ 2 := by
    unfold spatialRadius
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; ring
  have hrad_sqrt : S.R_end < Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    rw [hr12_sq, Real.sqrt_sq (lt_trans S.R_end_pos hr_gt).le]; exact hr_gt
  have hinv : S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) +
      S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) =
      S.g.form (S.endChart x') (S.Φ₁ (S.endChart x')) (S.Φ₁ (S.endChart x')) +
      S.g.form (S.endChart x') (S.Φ₂ (S.endChart x')) (S.Φ₂ (S.endChart x')) := by
    rw [← hrot_eq, S.endChart_axial θ₁ θ₂ x hr_gt, gΦ₁Φ₁_axial, gΦ₂Φ₂_axial]
  rw [hinv, endChart_Φ₁_eq S hrad_sqrt, endChart_Φ₂_eq S hrad_sqrt]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  set g22 := S.g.form (S.endChart x')
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
  set g44 := S.g.form (S.endChart x')
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
  have hr_ge1 : 1 ≤ spatialRadius x' := by rw [hrad_eq]; linarith
  have hr_pos : 0 < spatialRadius x' := by linarith
  have hr_rpow : (spatialRadius x') ^ (-S.α_decay) ≤ (spatialRadius x') ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith [S.α_decay_ge])
  have hr_inv_sq : (spatialRadius x') ^ (-(2 : ℝ)) = (spatialRadius x' ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr_pos.le, Real.rpow_two]
  have hr_sq_ge : 2 * C_pos ≤ spatialRadius x' ^ 2 := by
    rw [hrad_eq]
    exact le_trans hRg_sq (by nlinarith [hRg_one])
  have hdec2 : |g22 - 1| ≤ 1 / 2 := by
    have h := hC₂ x' (hrad_eq.symm ▸ hr_gt)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 2 2 = 1 by simp [minkowski5],
      Nat.cast_zero, sub_zero] at h
    calc |g22 - 1| ≤ C₂ * (spatialRadius x') ^ (-S.α_decay) := h
      _ ≤ |C₂| * (spatialRadius x') ^ (-S.α_decay) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_nonneg hr_pos.le _)
      _ ≤ |C₂| * (spatialRadius x' ^ 2)⁻¹ := by
          rw [← hr_inv_sq]; exact mul_le_mul_of_nonneg_left hr_rpow (abs_nonneg C₂)
      _ ≤ C_pos * (2 * C_pos)⁻¹ := by
          have hC2_le : |C₂| ≤ C_pos := le_trans (by linarith [abs_nonneg C₄]) (le_max_left _ _)
          have hinv_le : (spatialRadius x' ^ 2)⁻¹ ≤ (2 * C_pos)⁻¹ :=
            inv_anti₀ (by positivity) hr_sq_ge
          exact mul_le_mul hC2_le hinv_le (by positivity) hCpos.le
      _ = 1 / 2 := by field_simp [hCpos.ne']
  have hdec4 : |g44 - 1| ≤ 1 / 2 := by
    have h := hC₄ x' (hrad_eq.symm ▸ hr_gt)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 4 4 = 1 by simp [minkowski5],
      Nat.cast_zero, sub_zero] at h
    calc |g44 - 1| ≤ C₄ * (spatialRadius x') ^ (-S.α_decay) := h
      _ ≤ |C₄| * (spatialRadius x') ^ (-S.α_decay) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₄) (Real.rpow_nonneg hr_pos.le _)
      _ ≤ |C₄| * (spatialRadius x' ^ 2)⁻¹ := by
          rw [← hr_inv_sq]; exact mul_le_mul_of_nonneg_left hr_rpow (abs_nonneg C₄)
      _ ≤ C_pos * (2 * C_pos)⁻¹ := by
          have hC4_le : |C₄| ≤ C_pos := le_trans (by linarith [abs_nonneg C₂]) (le_max_left _ _)
          have hinv_le : (spatialRadius x' ^ 2)⁻¹ ≤ (2 * C_pos)⁻¹ :=
            inv_anti₀ (by positivity) hr_sq_ge
          exact mul_le_mul hC4_le hinv_le (by positivity) hCpos.le
      _ = 1 / 2 := by field_simp [hCpos.ne']
  have hg22 : (1 : ℝ) / 2 ≤ g22 := by linarith [(abs_le.mp hdec2).1]
  have hg44 : (1 : ℝ) / 2 ≤ g44 := by linarith [(abs_le.mp hdec4).1]
  have hcalc : r₁ * (r₁ * g22) + r₂ * (r₂ * g44) = r₁ ^ 2 * g22 + r₂ ^ 2 * g44 := by ring
  rw [hcalc]
  nlinarith [sq_nonneg r₁, sq_nonneg r₂, hr12_sq]

/-- Elementary path-connectedness of the open 4D spherical shell
`{x : Coord5 | x 0 = 0 ∧ r_lo < spatialRadius x ∧ spatialRadius x < r_hi}`. -/
private theorem isConnected_openShell {r_lo r_hi : ℝ} (hlo_pos : 0 < r_lo) (hlo_lt : r_lo < r_hi) :
    IsConnected {x : Coord5 | x 0 = 0 ∧ r_lo < spatialRadius x ∧ spatialRadius x < r_hi} := by
  let Shell : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ r_lo < spatialRadius x ∧ spatialRadius x < r_hi}
  let r_m : ℝ := (r_lo + r_hi) / 2
  have hrm_pos : 0 < r_m := by dsimp only [r_m]; linarith
  have hrm_lo : r_lo < r_m := by dsimp only [r_m]; linarith
  have hrm_hi : r_m < r_hi := by dsimp only [r_m]; linarith
  let x₀ : Coord5 := ![0, r_m, 0, 0, 0]
  have hx0_mem : x₀ ∈ Shell := by
    refine ⟨rfl, ?_, ?_⟩
    · change r_lo < Real.sqrt (r_m ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)
      simpa [Real.sqrt_sq hrm_pos.le] using hrm_lo
    · change Real.sqrt (r_m ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) < r_hi
      simpa [Real.sqrt_sq hrm_pos.le] using hrm_hi
  suffices hpc : IsPathConnected Shell from hpc.isConnected
  refine ⟨x₀, hx0_mem, fun x hx => ?_⟩
  -- Segment 1: radial scaling from `x` to `y := (r_m / r(x)) • x` (radius `r_m`)
  set rx : ℝ := spatialRadius x
  have hrx_pos : 0 < rx := lt_trans hlo_pos hx.2.1
  let y : Coord5 := (r_m / rx) • x
  have hy_rad : spatialRadius y = r_m := by
    unfold spatialRadius
    simp only [y, Pi.smul_apply, smul_eq_mul]
    have hsum : (r_m / rx * x 1) ^ 2 + (r_m / rx * x 2) ^ 2 +
        (r_m / rx * x 3) ^ 2 + (r_m / rx * x 4) ^ 2 = (r_m / rx) ^ 2 * rx ^ 2 := by
      have hr2 : rx ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
        dsimp only [rx]; unfold spatialRadius; exact Real.sq_sqrt (by positivity)
      rw [hr2]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hrm_pos.le hrx_pos.le),
      Real.sqrt_sq hrx_pos.le, div_mul_cancel₀ _ hrx_pos.ne']
  have hj1 : JoinedIn Shell x y := by
    refine ⟨{
      toFun := fun t => ((1 - (t : ℝ)) + (t : ℝ) * (r_m / rx)) • x
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const
      source' := by simp
      target' := by simp [y] }, fun t => ?_⟩
    set c : ℝ := (1 - (t : ℝ)) + (t : ℝ) * (r_m / rx)
    have hc_pos : 0 < c := by
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      have h2 : 0 ≤ (t : ℝ) * (r_m / rx) := mul_nonneg t.2.1 (div_nonneg hrm_pos.le hrx_pos.le)
      by_cases ht0 : (t : ℝ) = 0
      · dsimp only [c]; rw [ht0]; norm_num
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        dsimp only [c]; linarith [mul_pos htp (div_pos hrm_pos hrx_pos)]
    have hcrx : c * rx = (1 - (t : ℝ)) * rx + (t : ℝ) * r_m := by
      dsimp only [c]; field_simp [hrx_pos.ne']
    have hrad : spatialRadius (c • x) = c * rx := by
      unfold spatialRadius; simp only [Pi.smul_apply, smul_eq_mul]
      have hr2 : rx ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
        dsimp only [rx]; unfold spatialRadius; exact Real.sq_sqrt (by positivity)
      have hsum : (c * x 1) ^ 2 + (c * x 2) ^ 2 + (c * x 3) ^ 2 + (c * x 4) ^ 2 = c ^ 2 * rx ^ 2 := by
        rw [hr2]; ring
      rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le, Real.sqrt_sq hrx_pos.le]
    have hrx_lo : r_lo < rx := hx.2.1
    have hrx_hi : rx < r_hi := hx.2.2
    have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
    refine ⟨by simp [hx.1], ?_, ?_⟩
    · change r_lo < spatialRadius (c • x); rw [hrad, hcrx]
      have hmin_gt : r_lo < min rx r_m := lt_min hrx_lo hrm_lo
      nlinarith [min_le_left rx r_m, min_le_right rx r_m]
    · change spatialRadius (c • x) < r_hi; rw [hrad, hcrx]
      have hmax_lt : max rx r_m < r_hi := max_lt hrx_hi hrm_hi
      nlinarith [le_max_left rx r_m, le_max_right rx r_m]
  -- Segment 2: `axialRot5` from `y` to `z := ![0, r₁, 0, r₂, 0]` (constant radius `r_m`)
  obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (y 1, y 2)
  obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (y 3, y 4)
  set r₁ : ℝ := Real.sqrt (y 1 ^ 2 + y 2 ^ 2)
  set r₂ : ℝ := Real.sqrt (y 3 ^ 2 + y 4 ^ 2)
  let z : Coord5 := ![0, r₁, 0, r₂, 0]
  have hy0 : y 0 = 0 := by simp [y, hx.1]
  have hrot_z : axialRot5 θ₁ θ₂ y = z := by
    ext i; fin_cases i
    · simpa [axialRot5, z] using hy0
    · exact congrArg Prod.fst hθ₁
    · exact congrArg Prod.snd hθ₁
    · exact congrArg Prod.fst hθ₂
    · exact congrArg Prod.snd hθ₂
  have hj2 : JoinedIn Shell y z := by
    refine ⟨{
      toFun := fun t => axialRot5 ((t : ℝ) * θ₁) ((t : ℝ) * θ₂) y
      continuous_toFun := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const).sub
            ((Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)
        · exact ((Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const).add
            ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)
        · exact ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const).sub
            ((Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)
        · exact ((Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const).add
            ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)
      source' := by ext i; fin_cases i <;> simp [axialRot5]
      target' := by simpa using hrot_z }, fun t => ?_⟩
    refine ⟨by simpa [axialRot5] using hy0, ?_, ?_⟩
    · change r_lo < spatialRadius (axialRot5 ((t : ℝ) * θ₁) ((t : ℝ) * θ₂) y)
      rw [spatialRadius_axialRot5, hy_rad]; exact hrm_lo
    · change spatialRadius (axialRot5 ((t : ℝ) * θ₁) ((t : ℝ) * θ₂) y) < r_hi
      rw [spatialRadius_axialRot5, hy_rad]; exact hrm_hi
  -- Segment 3: circular arc in `(x₁, x₃)` plane from `z = ![0, r₁, 0, r₂, 0]` to `x₀ = ![0, r_m, 0, 0, 0]`
  have hr12_sq : r₁ ^ 2 + r₂ ^ 2 = r_m ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hy_rad]
    unfold spatialRadius; rw [Real.sq_sqrt (by positivity)]; ring
  let w_c : ℂ := ⟨r₁ / r_m, r₂ / r_m⟩
  have hwc_norm : ‖w_c‖ = 1 := by
    have hsq : ‖w_c‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [w_c]
      field_simp [hrm_pos.ne']; linarith
    nlinarith [norm_nonneg w_c]
  let α : ℝ := Complex.arg w_c
  have hcos_α : r_m * Real.cos α = r₁ := by
    have hd := Complex.norm_mul_exp_arg_mul_I w_c
    rw [hwc_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hd
    have hre := congrArg Complex.re hd
    simp only [w_c, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero] at hre
    rw [show α = Complex.arg w_c from rfl, hre, mul_div_cancel₀ _ hrm_pos.ne']
  have hsin_α : r_m * Real.sin α = r₂ := by
    have hd := Complex.norm_mul_exp_arg_mul_I w_c
    rw [hwc_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hd
    have him := congrArg Complex.im hd
    simp only [w_c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at him
    rw [show α = Complex.arg w_c from rfl, him, mul_div_cancel₀ _ hrm_pos.ne']
  have hj3 : JoinedIn Shell z x₀ := by
    refine ⟨{
      toFun := fun t => ![0, r_m * Real.cos ((1 - (t : ℝ)) * α), 0, r_m * Real.sin ((1 - (t : ℝ)) * α), 0]
      continuous_toFun := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const.mul (Real.continuous_cos.comp
            ((continuous_const.sub continuous_subtype_val).mul continuous_const))
        · exact continuous_const
        · exact continuous_const.mul (Real.continuous_sin.comp
            ((continuous_const.sub continuous_subtype_val).mul continuous_const))
        · exact continuous_const
      source' := by ext i; fin_cases i <;> simp [z, hcos_α, hsin_α]
      target' := by ext i; fin_cases i <;> simp [x₀] }, fun t => ?_⟩
    have hrad : spatialRadius ![0, r_m * Real.cos ((1 - (t : ℝ)) * α), 0,
        r_m * Real.sin ((1 - (t : ℝ)) * α), 0] = r_m := by
      unfold spatialRadius
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have hsum : (r_m * Real.cos ((1 - (t : ℝ)) * α)) ^ 2 +
          (r_m * Real.sin ((1 - (t : ℝ)) * α)) ^ 2 = r_m ^ 2 := by
        calc _ = r_m ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
          _ = r_m ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsum, Real.sqrt_sq hrm_pos.le]
    exact ⟨rfl, hrad.symm ▸ hrm_lo, hrad.symm ▸ hrm_hi⟩
  exact (hj1.trans (hj2.trans hj3)).symm

/-- For every `R > S.R_end`, the bounded-radius part `S.slice \ endRegionOf S.endChart R` of the
partial Cauchy slice is compact in `S.M`. -/
theorem isCompact_slice_le_radius (S : SmoothVacuumBlackHoleExterior) {R : ℝ} (hR : S.R_end < R) :
    IsCompact (S.slice \ endRegionOf S.endChart R) := by
  let φNormSq : S.M → ℝ := fun p =>
    S.g.form p (S.Φ₁ p) (S.Φ₁ p) + S.g.form p (S.Φ₂ p) (S.Φ₂ p)
  have hφ_cont : Continuous φNormSq := (continuous_gΦ₁Φ₁ S).add (continuous_gΦ₂Φ₂ S)
  obtain ⟨R_g, hRg_end, hRg_low⟩ := endChart_gΦ_sum_lower S
  -- Step 1: Open + compact neighborhood `K₀ ⊆ U_N ⊆ N` of `K₀ := S.slice \ S.endRegion` in `S.M`
  let K₀ : Set S.M := S.slice \ S.endRegion
  have hK0_comp : IsCompact K₀ := S.slice_compact_core
  have hex_UN : ∃ (U_N N : Set S.M), IsOpen U_N ∧ IsCompact N ∧ K₀ ⊆ U_N ∧ U_N ⊆ N := by
    have hpt : ∀ p : S.M, ∃ (Up Np : Set S.M), IsOpen Up ∧ IsCompact Np ∧ p ∈ Up ∧ Up ⊆ Np := fun p => by
      let e := chartAt Coord5 p
      obtain ⟨ε, hε, hcb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p)))
      let Up : Set S.M := e.source ∩ e ⁻¹' Metric.ball (e p) (ε / 2)
      let Np : Set S.M := e.symm '' Metric.closedBall (e p) (ε / 2)
      have hcb_sub : Metric.closedBall (e p) (ε / 2) ⊆ e.target := fun x hx =>
        hcb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε)))
      refine ⟨Up, Np, e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
        (isCompact_closedBall (e p) (ε / 2)).image_of_continuousOn (e.continuousOn_invFun.mono hcb_sub),
        ⟨mem_chart_source Coord5 p, Metric.mem_ball_self (half_pos hε)⟩, fun q hq => ?_⟩
      exact ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
    choose Up Np hUp_o hNp_c hpUp hUp_Np using hpt
    obtain ⟨F, hF⟩ := hK0_comp.elim_finite_subcover Up hUp_o (fun p _ => Set.mem_iUnion.mpr ⟨p, hpUp p⟩)
    refine ⟨⋃ p ∈ F, Up p, ⋃ p ∈ F, Np p, isOpen_biUnion fun p _ => hUp_o p,
      F.isCompact_biUnion fun p _ => hNp_c p, hF, Set.iUnion₂_mono fun p _ => hUp_Np p⟩
  obtain ⟨U_N, N, hUN_o, hN_c, hK0_UN, hUN_N⟩ := hex_UN
  -- Step 2: Radius `R₁` beyond `N` using `φNormSq` upper bound on compact `N`
  have hex_MN : ∃ M_N : ℝ, ∀ p ∈ N, φNormSq p ≤ M_N := by
    by_cases hNe : N.Nonempty
    · obtain ⟨p_max, _, hp_max⟩ := hN_c.exists_isMaxOn hNe hφ_cont.continuousOn
      exact ⟨φNormSq p_max, fun p hp => hp_max hp⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hNe⟩
  obtain ⟨M_N, hMN⟩ := hex_MN
  let R₁ : ℝ := max (max R R_g) (Real.sqrt (2 * max M_N 0 + 1) + 1) + 1
  have hR1_R : R < R₁ := by
    have : R ≤ max (max R R_g) (Real.sqrt (2 * max M_N 0 + 1) + 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hR1_Rg : R_g < R₁ := by
    have : R_g ≤ max (max R R_g) (Real.sqrt (2 * max M_N 0 + 1) + 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hR1_end : S.R_end < R₁ := lt_trans hR hR1_R
  have hR1_out_N : ∀ x : Coord5, x 0 = 0 → R₁ ≤ spatialRadius x → S.endChart x ∉ N := fun x hx0 hxr hpN => by
    have hlow := hRg_low x hx0 (le_trans hR1_Rg.le hxr)
    have hup := hMN _ hpN
    have h1 : Real.sqrt (2 * max M_N 0 + 1) < R₁ := by
      have := le_max_right (max R R_g) (Real.sqrt (2 * max M_N 0 + 1) + 1); linarith
    have h2 : 2 * max M_N 0 + 1 < R₁ ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
      rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at this
    have h3 : R₁ ^ 2 ≤ spatialRadius x ^ 2 := by nlinarith [S.R_end_pos]
    linarith [le_max_left M_N 0]
  -- Step 3: Compact `K_bd := S.endChartInv '' (S.slice ∩ (N \ U_N))` yields lower radius `r_min ∈ (S.R_end, R₁)`
  let B_bd : Set S.M := S.slice ∩ (N \ U_N)
  have hBbd_comp : IsCompact B_bd :=
    hN_c.of_isClosed_subset (S.slice_closed.inter (hN_c.isClosed.sdiff hUN_o))
      (fun _ hp => hp.2.1)
  have hBbd_sub_end : B_bd ⊆ S.endRegion := fun p hp => by
    by_contra hnot
    exact hp.2.2 (hK0_UN ⟨hp.1, hnot⟩)
  let K_bd : Set Coord5 := S.endChartInv '' B_bd
  have hKbd_comp : IsCompact K_bd :=
    hBbd_comp.image_of_continuousOn (S.endChartInv_smooth.continuousOn.mono hBbd_sub_end)
  have hKbd_dom : ∀ x ∈ K_bd, x 0 = 0 ∧ S.R_end < spatialRadius x := by
    rintro _ ⟨p, hp, rfl⟩
    have hmem : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hp.1, hBbd_sub_end hp⟩
    rw [S.slice_end_compat] at hmem
    rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, rfl⟩
    rw [S.endChart_left_inv x hx_dom]
    exact ⟨hx0, hx_dom⟩
  have hrad_cont : Continuous spatialRadius :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hex_rmin : ∃ r_min : ℝ, S.R_end < r_min ∧ r_min < R₁ ∧
      ∀ x ∈ K_bd, r_min ≤ spatialRadius x := by
    by_cases hKe : K_bd.Nonempty
    · obtain ⟨x_min, hx_min, hmin⟩ := hKbd_comp.exists_isMinOn hKe hrad_cont.continuousOn
      have hgt : S.R_end < spatialRadius x_min := (hKbd_dom x_min hx_min).2
      refine ⟨min ((S.R_end + spatialRadius x_min) / 2) ((S.R_end + R₁) / 2),
        lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
        fun x hx => le_trans (min_le_left _ _) (by
          have hle : spatialRadius x_min ≤ spatialRadius x := hmin hx
          linarith [hle, hgt])⟩
    · refine ⟨(S.R_end + R₁) / 2, by linarith, by linarith, fun x hx => absurd ⟨x, hx⟩ hKe⟩
  obtain ⟨r_min, hrmin_gt, hrmin_lt, hrmin_le⟩ := hex_rmin
  -- Step 4: Connected open shell `C_low` is partitioned into `U_N` and `Nᶜ` → must lie in `N`!
  let C_low : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ S.R_end < spatialRadius x ∧ spatialRadius x < r_min}
  have hClow_conn : IsConnected C_low := isConnected_openShell S.R_end_pos hrmin_gt
  have hClow_sub_dom : C_low ⊆ endDomain S.R_end := fun _ hx => hx.2.1
  have hdom_open : IsOpen (endDomain S.R_end) := isOpen_lt continuous_const hrad_cont
  let O₁ : Set Coord5 := endDomain S.R_end ∩ S.endChart ⁻¹' U_N
  let O₂ : Set Coord5 := endDomain S.R_end ∩ S.endChart ⁻¹' Nᶜ
  have hO1_o : IsOpen O₁ := S.endChart_smooth.continuousOn.isOpen_inter_preimage hdom_open hUN_o
  have hO2_o : IsOpen O₂ := S.endChart_smooth.continuousOn.isOpen_inter_preimage hdom_open hN_c.isClosed.isOpen_compl
  have hClow_cov : C_low ⊆ O₁ ∪ O₂ := fun x hx => by
    by_cases hpN : S.endChart x ∈ N
    · left
      refine ⟨hx.2.1, ?_⟩
      by_contra hnotUN
      have hp_sl : S.endChart x ∈ S.slice := by
        have h : S.endChart x ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
          rw [S.slice_end_compat]; exact ⟨x, ⟨hx.2.1, hx.1⟩, rfl⟩
        exact h.1
      have hx_Kbd : x ∈ K_bd := ⟨S.endChart x, ⟨hp_sl, hpN, hnotUN⟩, S.endChart_left_inv x hx.2.1⟩
      linarith [hrmin_le x hx_Kbd, hx.2.2]
    · exact Or.inr ⟨hx.2.1, hpN⟩
  have hClow_in_N : ∀ x ∈ C_low, S.endChart x ∈ N := by
    by_contra hnot; push Not at hnot
    obtain ⟨x_out, hx_out_C, hx_out_N⟩ := hnot
    have hdisj : Disjoint O₁ O₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 (hUN_N h1.2)
    have hClow_not_O1 : ∀ x ∈ C_low, x ∉ O₁ := fun x hx hx1 => by
      have hne1 : (C_low ∩ O₁).Nonempty := ⟨x, hx, hx1⟩
      have hne2 : (C_low ∩ O₂).Nonempty := ⟨x_out, hx_out_C, hx_out_C.2.1, hx_out_N⟩
      obtain ⟨z, hzC, hz1, hz2⟩ := hClow_conn.isPreconnected O₁ O₂ hO1_o hO2_o hClow_cov hne1 hne2
      exact Set.disjoint_left.mp hdisj hz1 hz2
    have hClow_O2 : ∀ x ∈ C_low, S.endChart x ∉ N := fun x hx =>
      ((hClow_cov hx).resolve_left (hClow_not_O1 x hx)).2
    -- Compact annulus `Ann := {x | x 0 = 0 ∧ r_min ≤ r(x) ≤ R₁}`
    let Ann : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ r_min ≤ spatialRadius x ∧ spatialRadius x ≤ R₁}
    have hAnn_comp : IsCompact Ann := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-R₁) R₁) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      refine hbox.of_isClosed_subset
        ((isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
          ((isClosed_le continuous_const hrad_cont).inter (isClosed_le hrad_cont continuous_const)))
        fun x hx i _ => ?_
      have hsq_le : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R₁ ^ 2 := by
        have h1 : Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) ≤ R₁ := hx.2.2
        have h2 := Real.sq_sqrt (by positivity : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)
        nlinarith [Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)]
      change x i ∈ Set.Icc (-R₁) R₁
      fin_cases i
      · change x 0 ∈ Set.Icc (-R₁) R₁; simp [hx.1, (lt_trans S.R_end_pos hR1_end).le]
      · change x 1 ∈ Set.Icc (-R₁) R₁
        exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]) (lt_trans S.R_end_pos hR1_end).le)
      · change x 2 ∈ Set.Icc (-R₁) R₁
        exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]) (lt_trans S.R_end_pos hR1_end).le)
      · change x 3 ∈ Set.Icc (-R₁) R₁
        exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]) (lt_trans S.R_end_pos hR1_end).le)
      · change x 4 ∈ Set.Icc (-R₁) R₁
        exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]) (lt_trans S.R_end_pos hR1_end).le)
    let A : Set Coord5 := Ann ∩ S.endChart ⁻¹' N
    have hAnn_sub_dom : Ann ⊆ endDomain S.R_end := fun _ hx => lt_of_lt_of_le hrmin_gt hx.2.1
    have hA_comp : IsCompact A := by
      have hA_cl : IsClosed (Ann ∩ (endDomain S.R_end ∩ S.endChart ⁻¹' N)) := by
        have h1 : IsClosed (Ann \ O₂) := hAnn_comp.isClosed.sdiff hO2_o
        have heq : Ann ∩ (endDomain S.R_end ∩ S.endChart ⁻¹' N) = Ann \ O₂ := by
          ext x; constructor
          · rintro ⟨hxA, _, hxN⟩; exact ⟨hxA, fun h => h.2 hxN⟩
          · rintro ⟨hxA, hnot⟩
            refine ⟨hxA, hAnn_sub_dom hxA, ?_⟩
            by_contra hN; exact hnot ⟨hAnn_sub_dom hxA, hN⟩
        rw [heq]; exact h1
      have hA_eq : A = Ann ∩ (endDomain S.R_end ∩ S.endChart ⁻¹' N) := by
        ext x; exact ⟨fun h => ⟨h.1, hAnn_sub_dom h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hA_eq]
      exact hAnn_comp.of_isClosed_subset hA_cl Set.inter_subset_left
    have hEA_closed : IsClosed (S.endChart '' A) :=
      (hA_comp.image_of_continuousOn (S.endChart_smooth.continuousOn.mono
        (Set.inter_subset_left.trans hAnn_sub_dom))).isClosed
    have hEA_eq : S.slice ∩ N ∩ S.endRegion = S.endChart '' A := by
      ext p; constructor
      · rintro ⟨⟨hp_sl, hp_N⟩, hp_end⟩
        have hmem : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hp_sl, hp_end⟩
        rw [S.slice_end_compat] at hmem
        rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, rfl⟩
        refine ⟨x, ⟨⟨hx0, ?_, ?_⟩, hp_N⟩, rfl⟩
        · by_contra hlt; exact hClow_O2 x ⟨hx0, hx_dom, lt_of_not_ge hlt⟩ hp_N
        · by_contra hgt; exact hR1_out_N x hx0 (le_of_not_ge hgt) hp_N
      · rintro ⟨x, ⟨hxA, hxN⟩, rfl⟩
        have hmem : S.endChart x ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
          rw [S.slice_end_compat]; exact ⟨x, ⟨hAnn_sub_dom hxA, hxA.1⟩, rfl⟩
        exact ⟨⟨hmem.1, hxN⟩, hmem.2⟩
    -- Partition connected `S.slice` into two disjoint open sets `U_N \ (S.endChart '' A)` and `S.endRegion`!
    let W₁ : Set S.M := U_N \ (S.endChart '' A)
    let W₂ : Set S.M := S.endRegion
    have hW1_o : IsOpen W₁ := hUN_o.sdiff hEA_closed
    have hW2_o : IsOpen W₂ := S.endChart_open
    have hcov : S.slice ⊆ W₁ ∪ W₂ := fun p hp => by
      by_cases hp_end : p ∈ S.endRegion
      · exact Or.inr hp_end
      · left
        refine ⟨hK0_UN ⟨hp, hp_end⟩, fun hpA => ?_⟩
        rw [← hEA_eq] at hpA; exact hp_end hpA.2
    have hne1 : (S.slice ∩ W₁).Nonempty := by
      obtain ⟨q_H⟩ := S.connH.toNonempty
      have hhor_mem : S.horizonEmb q_H ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) := by
        rw [← S.horizonEmb_range]; exact ⟨q_H, rfl⟩
      have hhor_not_ext : S.horizonEmb q_H ∉ S.exterior := by
        have h : S.horizonEmb q_H ∈ frontier S.exterior := hhor_mem.2
        rw [(isOpen_exterior S).frontier_eq] at h; exact h.2
      have hhor_not_end : S.horizonEmb q_H ∉ S.endRegion := fun h =>
        hhor_not_ext (endRegion_subset_exterior S h)
      refine ⟨S.horizonEmb q_H, hhor_mem.1, hK0_UN ⟨hhor_mem.1, hhor_not_end⟩, fun hpA => ?_⟩
      rw [← hEA_eq] at hpA; exact hhor_not_end hpA.2
    have hne2 : (S.slice ∩ W₂).Nonempty := by
      let x_big : Coord5 := ![0, S.R_end + 1, 0, 0, 0]
      have hx_dom : x_big ∈ endDomain S.R_end := by
        change S.R_end < Real.sqrt ((S.R_end + 1) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)
        have hpos : 0 ≤ S.R_end + 1 := by linarith [S.R_end_pos]
        simp [Real.sqrt_sq hpos]
      have hmem : S.endChart x_big ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
        rw [S.slice_end_compat]; exact ⟨x_big, ⟨hx_dom, rfl⟩, rfl⟩
      exact ⟨S.endChart x_big, hmem.1, hmem.2⟩
    obtain ⟨p, hp_sl, hp1, hp2⟩ := S.slice_connected.isPreconnected W₁ W₂ hW1_o hW2_o hcov hne1 hne2
    exact hp1.2 (by rw [← hEA_eq]; exact ⟨⟨hp_sl, hUN_N hp1.1⟩, hp2⟩)
  -- Step 5: Conclude `S.slice \ endRegionOf S.endChart R` is a closed subset of compact `N ∪ endChart '' Ann_R`!
  let R_top : ℝ := max R r_min
  let Ann_R : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ r_min ≤ spatialRadius x ∧ spatialRadius x ≤ R_top}
  have hRtop_pos : 0 < R_top := lt_of_lt_of_le (lt_trans S.R_end_pos hR) (le_max_left _ _)
  have hAnnR_comp : IsCompact Ann_R := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-R_top) R_top) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset
      ((isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
        ((isClosed_le continuous_const hrad_cont).inter (isClosed_le hrad_cont continuous_const)))
      fun x hx i _ => ?_
    have hsq_le : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R_top ^ 2 := by
      have h1 : Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) ≤ R_top := hx.2.2
      have h2 := Real.sq_sqrt (by positivity : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)
      nlinarith [Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)]
    change x i ∈ Set.Icc (-R_top) R_top
    fin_cases i
    · change x 0 ∈ Set.Icc (-R_top) R_top; simp [hx.1, hRtop_pos.le]
    · change x 1 ∈ Set.Icc (-R_top) R_top
      exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]) hRtop_pos.le)
    · change x 2 ∈ Set.Icc (-R_top) R_top
      exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]) hRtop_pos.le)
    · change x 3 ∈ Set.Icc (-R_top) R_top
      exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]) hRtop_pos.le)
    · change x 4 ∈ Set.Icc (-R_top) R_top
      exact abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]) hRtop_pos.le)
  have hAnnR_sub_dom : Ann_R ⊆ endDomain S.R_end := fun _ hx => lt_of_lt_of_le hrmin_gt hx.2.1
  have hbig_comp : IsCompact (N ∪ S.endChart '' Ann_R) :=
    hN_c.union (hAnnR_comp.image_of_continuousOn (S.endChart_smooth.continuousOn.mono hAnnR_sub_dom))
  have hendR_open : IsOpen (endRegionOf S.endChart R) := by
    have heq : endRegionOf S.endChart R = S.endRegion ∩ S.endChartInv ⁻¹' endDomain R := by
      ext p; constructor
      · rintro ⟨x, hxR, rfl⟩
        have hx_dom : x ∈ endDomain S.R_end := lt_trans hR hxR
        exact ⟨⟨x, hx_dom, rfl⟩, by rw [Set.mem_preimage, S.endChart_left_inv x hx_dom]; exact hxR⟩
      · rintro ⟨hp_end, hp_R⟩
        exact ⟨S.endChartInv p, hp_R, S.endChart_right_inv p hp_end⟩
    rw [heq]
    exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
      (isOpen_lt continuous_const hrad_cont)
  have hclosed : IsClosed (S.slice \ endRegionOf S.endChart R) := S.slice_closed.sdiff hendR_open
  have hsub : S.slice \ endRegionOf S.endChart R ⊆ N ∪ S.endChart '' Ann_R := by
    rintro p ⟨hp_sl, hp_notR⟩
    by_cases hp_end : p ∈ S.endRegion
    · have hmem : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hp_sl, hp_end⟩
      rw [S.slice_end_compat] at hmem
      rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, rfl⟩
      have hx_leR : spatialRadius x ≤ R := by
        by_contra hgt; exact hp_notR ⟨x, lt_of_not_ge hgt, rfl⟩
      by_cases hlt : spatialRadius x < r_min
      · exact Or.inl (hClow_in_N x ⟨hx0, hx_dom, hlt⟩)
      · exact Or.inr ⟨x, ⟨hx0, le_of_not_gt hlt, le_trans hx_leR (le_max_left _ _)⟩, rfl⟩
    · exact Or.inl (hUN_N (hK0_UN ⟨hp_sl, hp_end⟩))
  exact hbig_comp.of_isClosed_subset hclosed hsub

end BoundedRadiusCompactness

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
