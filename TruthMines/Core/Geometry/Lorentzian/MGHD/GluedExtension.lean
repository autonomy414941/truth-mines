module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.BoundaryExtension
import TruthMines.Core.Geometry.Lorentzian.MGHD.HarmonicPullback
import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity
import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalConvexity
import TruthMines.Core.Geometry.Lorentzian.MGHD.CauchyCover
import TruthMines.Core.Geometry.Lorentzian.MGHD.MaximalCommon
import TruthMines.Core.Geometry.Lorentzian.CausalDiamond
import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Extending a Common Subdevelopment Across a Spacelike Hyperboloid Cap

Given a `CommonSubdev D₁ D₂` and a smooth local isometry `ψ` defined on an open
spacelike-hyperboloid cap `W₁ = exp₁ '' S_φ` around a frontier point `r₁ ∈ I⁺(Σ₁)`
that agrees with `C.map` near the bottom slice `t = -ε`, this module glues `ψ`
onto `C.map` to produce a strictly larger `CommonSubdev D₁ D₂`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (splitChart)

universe uM uX uS

section DiffeoHelper

/-- A smooth map on a convex open subset of `Vec4` with `‖fderiv ℝ u y - id‖ ≤ 1/4`
is a smooth diffeomorphism onto its open image. -/
theorem partialHomeomorph_of_fderiv_close {U : Set Vec4} (oU : IsOpen U) (hconv : Convex ℝ U)
    {u : Vec4 → Vec4} (hu_sm : ContDiffOn ℝ ∞ u U)
    (hclose : ∀ y ∈ U, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4) :
    ∃ e : OpenPartialHomeomorph Vec4 Vec4,
      e.source = U ∧ e.target = u '' U ∧ (∀ y : Vec4, e y = u y) ∧
      ContDiffOn ℝ ∞ (e : Vec4 → Vec4) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : Vec4 → Vec4) e.target := by
  classical
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy =>
    (hu_sm.contDiffAt (oU.mem_nhds hy)).differentiableAt (by simp)
  have hlow := (dist_bounds_of_fderiv_close hconv (by norm_num) hdiff hclose).2.1
  have hinj : InjOn u U := fun x hx y hy hxy => by
    have h := hlow x hx y hy
    rw [hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hlocal (y : Vec4) (hy : y ∈ U) :
      ∃ f : OpenPartialHomeomorph Vec4 Vec4,
        y ∈ f.source ∧ f.source ⊆ U ∧ (∀ x, f x = u x) ∧
        ContDiffOn ℝ ∞ (f.symm : Vec4 → Vec4) f.target := by
    let D := ContinuousLinearMap.id ℝ Vec4 - fderiv ℝ u y
    have hD : ‖D‖ < 1 := by
      calc ‖D‖ = ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ := norm_sub_rev _ _
        _ ≤ 1 / 4 := hclose y hy
        _ < 1 := by norm_num
    have hu_eq : fderiv ℝ u y = 1 - D := by ext v; simp [D]
    have hunit : IsUnit (fderiv ℝ u y) := hu_eq ▸ isUnit_one_sub_of_norm_lt_one hD
    obtain ⟨eu, heu⟩ := hunit
    let eL : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse eu.val eu.inv
      (fun w => by change (eu.inv * eu.val) w = w; rw [eu.inv_val]; rfl)
      (fun w => by change (eu.val * eu.inv) w = w; rw [eu.val_inv]; rfl)
    have hstrict : HasStrictFDerivAt u (eL : Vec4 →L[ℝ] Vec4) y := by
      have hc := hu_sm.contDiffAt (oU.mem_nhds hy)
      have hs := hc.hasStrictFDerivAt (by simp)
      have hfd : (eL : Vec4 →L[ℝ] Vec4) = fderiv ℝ u y := heu
      exact hfd ▸ hs
    let f₀ := hstrict.toOpenPartialHomeomorph u
    let f := f₀.restrOpen U oU
    refine ⟨f, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy⟩, fun _ hx => hx.2,
      fun _ => rfl, fun z hz => ?_⟩
    have hzf : z ∈ f₀.target := hz.1
    have hxz : f₀.symm z ∈ f.source := f.map_target hz
    have hsm_at : ContDiffAt ℝ ∞ (u : Vec4 → Vec4) (f₀.symm z) :=
      hu_sm.contDiffAt (oU.mem_nhds hxz.2)
    have hloc_eq : (f₀.symm : Vec4 → Vec4) =ᶠ[𝓝 z] (f.symm : Vec4 → Vec4) :=
      Filter.mem_of_superset (f.open_target.mem_nhds hz) fun _ _ => rfl
    have hsm_inv : ContDiffAt ℝ ∞ (f₀.symm : Vec4 → Vec4) z := by
      have hunit_x : IsUnit (fderiv ℝ u (f₀.symm z)) := by
        let Dx := ContinuousLinearMap.id ℝ Vec4 - fderiv ℝ u (f₀.symm z)
        have hDx : ‖Dx‖ < 1 := by
          calc ‖Dx‖ = ‖fderiv ℝ u (f₀.symm z) - ContinuousLinearMap.id ℝ Vec4‖ := norm_sub_rev _ _
            _ ≤ 1 / 4 := hclose _ hxz.2
            _ < 1 := by norm_num
        have hx_eq : fderiv ℝ u (f₀.symm z) = 1 - Dx := by ext v; simp [Dx]
        exact hx_eq ▸ isUnit_one_sub_of_norm_lt_one hDx
      obtain ⟨ex, hex⟩ := hunit_x
      let eLx : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse ex.val ex.inv
        (fun w => by change (ex.inv * ex.val) w = w; rw [ex.inv_val]; rfl)
        (fun w => by change (ex.val * ex.inv) w = w; rw [ex.val_inv]; rfl)
      have hdf : HasFDerivAt u (eLx : Vec4 →L[ℝ] Vec4) (f₀.symm z) := by
        have := (hsm_at.differentiableAt (by simp)).hasFDerivAt
        have hfd : (eLx : Vec4 →L[ℝ] Vec4) = fderiv ℝ u (f₀.symm z) := hex
        exact hfd ▸ this
      exact f₀.contDiffAt_symm hzf hdf hsm_at
    exact (hsm_inv.congr_of_eventuallyEq hloc_eq).contDiffWithinAt
  have ho_tgt : IsOpen (u '' U) := isOpen_iff_mem_nhds.2 fun z ⟨y, hy, hyz⟩ => by
    obtain ⟨f, hyf, hfU, hf_eq, _⟩ := hlocal y hy
    have hz_f : z ∈ f.target := by rw [← hyz, ← hf_eq y]; exact f.map_source hyf
    refine Filter.mem_of_superset (f.open_target.mem_nhds hz_f) fun w hw => ?_
    refine ⟨f.symm w, hfU (f.map_target hw), ?_⟩
    rw [← hf_eq (f.symm w)]; exact f.right_inv hw
  let invF : Vec4 → Vec4 := Function.invFunOn u U
  have hleft : ∀ y ∈ U, invF (u y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hright : ∀ z ∈ u '' U, u (invF z) = z := fun _ ⟨y, hy, hyz⟩ => by rw [← hyz, hleft y hy]
  have hinv_mem : ∀ z ∈ u '' U, invF z ∈ U := fun _ ⟨y, hy, hyz⟩ => by rw [← hyz, hleft y hy]; exact hy
  have hinv_sm : ContDiffOn ℝ ∞ invF (u '' U) := fun z hz => by
    have hy := hinv_mem z hz
    obtain ⟨f, hyf, hfU, hf_eq, hf_sm⟩ := hlocal (invF z) hy
    have hz_f : z ∈ f.target := by rw [← hright z hz, ← hf_eq (invF z)]; exact f.map_source hyf
    have hev : (f.symm : Vec4 → Vec4) =ᶠ[𝓝 z] invF :=
      Filter.mem_of_superset (f.open_target.mem_nhds hz_f) fun w hw => by
        have hxU : f.symm w ∈ U := hfU (f.map_target hw)
        have hu_x : u (f.symm w) = w := by rw [← hf_eq (f.symm w)]; exact f.right_inv hw
        have hl : invF (u (f.symm w)) = f.symm w := hleft (f.symm w) hxU
        rw [hu_x] at hl; exact hl.symm
    exact ((hf_sm.contDiffAt (f.open_target.mem_nhds hz_f)).congr_of_eventuallyEq hev.symm).contDiffWithinAt
  exact ⟨{
    toFun := u
    invFun := invF
    source := U
    target := u '' U
    map_source' := fun y hy => ⟨y, hy, rfl⟩
    map_target' := hinv_mem
    left_inv' := hleft
    right_inv' := hright
    open_source := oU
    open_target := ho_tgt
    continuousOn_toFun := hu_sm.continuousOn
    continuousOn_invFun := hinv_sm.continuousOn
  }, rfl, rfl, fun _ => rfl, hu_sm, hinv_sm⟩

end DiffeoHelper

section HyperboloidCausality

private lemma matQuad_diff_bound {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ i j : Fin 4, |g i j - minkowskiMat i j| ≤ 1 / 64) (w : Vec4) :
    |Matrix.toBilin' g (fun i => w i) (fun i => w i) - Matrix.toBilin' minkowskiMat (fun i => w i) (fun i => w i)| ≤
      (1 / 16 : ℝ) * ∑ i : Fin 4, (w i) ^ 2 := by
  have h1 : Matrix.toBilin' g (fun i => w i) (fun i => w i) - Matrix.toBilin' minkowskiMat (fun i => w i) (fun i => w i) =
      ∑ i : Fin 4, ∑ j : Fin 4, (g i j - minkowskiMat i j) * w i * w j := by
    simp only [Matrix.toBilin'_apply]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  calc |∑ i : Fin 4, ∑ j : Fin 4, (g i j - minkowskiMat i j) * w i * w j|
      ≤ ∑ i : Fin 4, ∑ j : Fin 4, (1 / 128 : ℝ) * ((w i) ^ 2 + (w j) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul, mul_assoc]
        have h2 : 2 * (|w i| * |w j|) ≤ (w i) ^ 2 + (w j) ^ 2 := by
          have := sq_nonneg (|w i| - |w j|); nlinarith [sq_abs (w i), sq_abs (w j)]
        have := mul_le_mul_of_nonneg_right (hclose i j) (mul_nonneg (abs_nonneg (w i)) (abs_nonneg (w j)))
        linarith
    _ = (1 / 16 : ℝ) * ∑ i : Fin 4, (w i) ^ 2 := by
        simp only [Fin.sum_univ_four]; ring

private lemma spatial_nonneg_of_close {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ i j : Fin 4, |g i j - minkowskiMat i j| ≤ 1 / 64)
    {z : Vec4} (hz0 : z 0 = 0) : 0 ≤ Matrix.toBilin' g (fun i => z i) (fun i => z i) := by
  have hmink : Matrix.toBilin' minkowskiMat (fun i => z i) (fun i => z i) = ∑ i : Fin 3, (z i.succ) ^ 2 := by
    simp only [Matrix.toBilin'_apply]; rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]
    simp [minkowskiMat_entry, hz0, Fin.sum_univ_three]; ring
  have hsq : ∑ i : Fin 4, (z i) ^ 2 = ∑ i : Fin 3, (z i.succ) ^ 2 := by rw [Fin.sum_univ_succ, hz0]; ring
  have hdiff := matQuad_diff_bound hclose z
  rw [hmink, hsq] at hdiff
  have hnn : 0 ≤ ∑ i : Fin 3, (z i.succ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [(abs_le.1 hdiff).1, hnn]

/-- In a coordinate system where `|g - η| ≤ 1/64` and `e₀` is future timelike,
every future timelike vector `v` satisfies `v 0 > 0` and `‖(splitChart v).2‖ < 2 * v 0`. -/
theorem time_pos_and_speed_of_close {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ i j : Fin 4, |g i j - minkowskiMat i j| ≤ 1 / 64)
    {v : Vec4} (hv_tl : Matrix.toBilin' g (fun i => v i) (fun i => v i) < 0)
    (hv_fut : ∑ j : Fin 4, g 0 j * v j < 0) :
    0 < v 0 ∧ ‖(splitChart v).2‖ < 2 * v 0 := by
  have hmink : Matrix.toBilin' minkowskiMat (fun i => v i) (fun i => v i) =
      -(v 0) ^ 2 + ∑ i : Fin 3, (v i.succ) ^ 2 := by
    simp only [Matrix.toBilin'_apply]; rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]
    simp [minkowskiMat_entry, Fin.sum_univ_three]; ring
  have hsq_all : ∑ i : Fin 4, (v i) ^ 2 = (v 0) ^ 2 + ∑ i : Fin 3, (v i.succ) ^ 2 := by
    rw [Fin.sum_univ_succ]
  have hbd := (abs_le.1 (matQuad_diff_bound hclose v)).1
  have hspace_lt : ∑ i : Fin 3, (v i.succ) ^ 2 < 2 * (v 0) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin 3, (v i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i.succ)
    linarith [hv_tl, hmink, hsq_all, hbd, sq_nonneg (v 0), hnn]
  have hsp_norm_sq : ‖(splitChart v).2‖ ^ 2 = ∑ i : Fin 3, (v i.succ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have hv0_ne : v 0 ≠ 0 := fun h0 => by
    have : 0 ≤ ∑ i : Fin 3, (v i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i.succ)
    rw [h0] at hspace_lt; linarith
  have hsp_le_2 : ∀ i : Fin 3, |v i.succ| ≤ 2 * |v 0| := fun i => by
    have h1 := Finset.single_le_sum (fun j : Fin 3 => fun _ => sq_nonneg (v j.succ)) (Finset.mem_univ i)
    have h2 : |v i.succ| ^ 2 ≤ (2 * |v 0|) ^ 2 := by rw [sq_abs]; nlinarith [sq_abs (v 0), h1, hspace_lt]
    nlinarith [abs_nonneg (v i.succ), abs_nonneg (v 0), h2]
  have hg00 : g 0 0 ≤ -63 / 64 := by
    have h := (abs_le.1 (hclose 0 0)).2; simp [minkowskiMat_entry] at h; linarith
  have hg0s (i : Fin 3) : |g 0 i.succ| ≤ 1 / 64 := by
    have h := hclose 0 i.succ; simp only [minkowskiMat_entry, Ne.symm (Fin.succ_ne_zero i), ↓reduceIte, sub_zero] at h; exact h
  have hoff : |∑ i : Fin 3, g 0 i.succ * v i.succ| ≤ (3 / 32 : ℝ) * |v 0| := by
    calc |∑ i : Fin 3, g 0 i.succ * v i.succ|
        ≤ ∑ i : Fin 3, |g 0 i.succ| * |v i.succ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      _ ≤ ∑ _i : Fin 3, (1 / 64 : ℝ) * (2 * |v 0|) :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hg0s i) (hsp_le_2 i) (abs_nonneg _) (by norm_num)
      _ = (3 / 32 : ℝ) * |v 0| := by simp [Finset.sum_const, Fintype.card_fin]; ring
  have hv0_pos : 0 < v 0 := by
    rw [Fin.sum_univ_succ] at hv_fut
    by_contra hle; push Not at hle
    have hneg : v 0 < 0 := lt_of_le_of_ne hle hv0_ne
    have habs : |v 0| = -v 0 := abs_of_neg hneg
    have hterm0 : (-63 / 64 : ℝ) * v 0 ≤ g 0 0 * v 0 := mul_le_mul_of_nonpos_right hg00 hneg.le
    have hoff_l := (abs_le.1 hoff).1
    rw [habs] at hoff_l; linarith
  refine ⟨hv0_pos, ?_⟩
  have hsq : ‖(splitChart v).2‖ ^ 2 < (2 * v 0) ^ 2 := by rw [hsp_norm_sq]; nlinarith [hspace_lt]
  nlinarith [norm_nonneg ((splitChart v).2), hv0_pos, hsq]

/-- Any two future timelike vectors for a symmetric matrix close to Minkowski have
strictly negative pairing. -/
private lemma timelike_pair_neg_of_close {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : g.IsSymm) (hclose : ∀ i j : Fin 4, |g i j - minkowskiMat i j| ≤ 1 / 64)
    {ξ v : Vec4}
    (hξ_tl : Matrix.toBilin' g (fun i => ξ i) (fun i => ξ i) < 0)
    (hξ_fut : ∑ j : Fin 4, g 0 j * ξ j < 0)
    (hv_tl : Matrix.toBilin' g (fun i => v i) (fun i => v i) < 0)
    (hv_fut : ∑ j : Fin 4, g 0 j * v j < 0) :
    ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * v b < 0 := by
  obtain ⟨hξ0, _⟩ := time_pos_and_speed_of_close hclose hξ_tl hξ_fut
  have hg00' : g 0 0 < 0 := by
    have h := (abs_le.1 (hclose 0 0)).2; simp [minkowskiMat_entry] at h; linarith
  have hsym (a b : Fin 4) : g a b = g b a := by
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hg_sym b) a
  have hne_zero (w : Vec4) (hw_tl : Matrix.toBilin' g (fun a => w a) (fun a => w a) < 0)
      (hw_fut : ∑ j : Fin 4, g 0 j * w j < 0) :
      ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * w b ≠ 0 := by
    intro h0
    obtain ⟨hw0, _⟩ := time_pos_and_speed_of_close hclose hw_tl hw_fut
    let z : Vec4 := (w 0) • ξ - (ξ 0) • w
    have hz_pos := spatial_nonneg_of_close hclose (z := z) (by simp [z]; ring)
    have hz_neg : Matrix.toBilin' g (fun a => z a) (fun a => z a) =
        (w 0) ^ 2 * Matrix.toBilin' g (fun a => ξ a) (fun a => ξ a) +
        (ξ 0) ^ 2 * Matrix.toBilin' g (fun a => w a) (fun a => w a) := by
      simp only [Matrix.toBilin'_apply]
      have h0sym : ∑ a : Fin 4, ∑ b : Fin 4, g a b * w a * ξ b = 0 := by
        rw [Finset.sum_comm]
        have : ∑ b : Fin 4, ∑ a : Fin 4, g a b * w a * ξ b = ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * w b :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hsym a b]; ring
        rw [this, h0]
      have hexp (a b : Fin 4) : g a b * z a * z b =
          (w 0) ^ 2 * (g a b * ξ a * ξ b) + (ξ 0) ^ 2 * (g a b * w a * w b) -
          (w 0 * ξ 0) * (g a b * ξ a * w b + g a b * w a * ξ b) := by
        simp [z]; ring
      have hsw (u : Fin 4 → ℝ) : ∑ i : Fin 4, ∑ j : Fin 4, u i * g i j * u j = ∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * u b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsw]
      calc ∑ a : Fin 4, ∑ b : Fin 4, g a b * z a * z b
          = ∑ a : Fin 4, ∑ b : Fin 4, ((w 0) ^ 2 * (g a b * ξ a * ξ b) + (ξ 0) ^ 2 * (g a b * w a * w b) -
              (w 0 * ξ 0) * (g a b * ξ a * w b + g a b * w a * ξ b)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hexp a b
        _ = (w 0) ^ 2 * ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * ξ b +
            (ξ 0) ^ 2 * ∑ a : Fin 4, ∑ b : Fin 4, g a b * w a * w b -
            (w 0 * ξ 0) * (∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * w b + ∑ a : Fin 4, ∑ b : Fin 4, g a b * w a * ξ b) := by
          have ha (a : Fin 4) : ∑ b : Fin 4, ((w 0) ^ 2 * (g a b * ξ a * ξ b) + (ξ 0) ^ 2 * (g a b * w a * w b) -
              (w 0 * ξ 0) * (g a b * ξ a * w b + g a b * w a * ξ b)) =
              (w 0) ^ 2 * ∑ b : Fin 4, g a b * ξ a * ξ b + (ξ 0) ^ 2 * ∑ b : Fin 4, g a b * w a * w b -
              (w 0 * ξ 0) * (∑ b : Fin 4, g a b * ξ a * w b + ∑ b : Fin 4, g a b * w a * ξ b) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [ha]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (w 0) ^ 2 * ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * ξ b +
            (ξ 0) ^ 2 * ∑ a : Fin 4, ∑ b : Fin 4, g a b * w a * w b := by rw [h0, h0sym]; ring
        _ = (w 0) ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4, ξ i * g i j * ξ j +
            (ξ 0) ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4, w i * g i j * w j := by rw [hsw ξ, hsw w]
    nlinarith [hz_pos, hz_neg, sq_pos_of_pos hw0, sq_pos_of_pos hξ0, hξ_tl, hw_tl]
  let f (s : ℝ) : ℝ := (1 - s) * (∑ j : Fin 4, g 0 j * ξ j) + s * (∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * v b)
  by_contra hge; push Not at hge
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous f).continuousOn (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩)
  let w : Vec4 := (1 - s) • EuclideanSpace.single 0 1 + s • v
  have hwe (a : Fin 4) : w a = (1 - s) * (if a = 0 then 1 else 0) + s * v a := by
    simp [w, EuclideanSpace.single]
  have hw_tl : Matrix.toBilin' g (fun a => w a) (fun a => w a) < 0 := by
    have hquad : Matrix.toBilin' g (fun a => w a) (fun a => w a) =
        (1 - s) ^ 2 * g 0 0 + 2 * (1 - s) * s * (∑ j : Fin 4, g 0 j * v j) +
          s ^ 2 * Matrix.toBilin' g (fun a => v a) (fun a => v a) := by
      simp only [Matrix.toBilin'_apply]
      have hsw (u : Fin 4 → ℝ) : ∑ i : Fin 4, ∑ j : Fin 4, u i * g i j * u j = ∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * u b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsw, hsw]; simp_rw [hwe]
      have ht (a b : Fin 4) : g a b * ((1 - s) * (if a = 0 then 1 else 0) + s * v a) *
          ((1 - s) * (if b = 0 then 1 else 0) + s * v b) =
          (1 - s) ^ 2 * (if a = 0 then if b = 0 then g a b else 0 else 0) +
          (1 - s) * s * ((if a = 0 then g a b * v b else 0) + (if b = 0 then g a b * v a else 0)) +
          s ^ 2 * (g a b * v a * v b) := by split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ a : Fin 4, ∑ b : Fin 4, (if a = 0 then if b = 0 then g a b else 0 else 0) = g 0 0 := by simp
      have h2 : ∑ a : Fin 4, ∑ b : Fin 4, (if a = 0 then g a b * v b else 0) = ∑ j : Fin 4, g 0 j * v j := by simp
      have h3 : ∑ a : Fin 4, ∑ b : Fin 4, (if b = 0 then g a b * v a else 0) = ∑ j : Fin 4, g 0 j * v j := by
        rw [Finset.sum_comm, Finset.sum_eq_single 0]
        · exact Finset.sum_congr rfl fun j _ => by simp only [↓reduceIte]; rw [hsym j 0]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have h23 : ∑ a : Fin 4, ∑ b : Fin 4, ((if a = 0 then g a b * v b else 0) + (if b = 0 then g a b * v a else 0)) =
          2 * ∑ j : Fin 4, g 0 j * v j := by
        simp_rw [Finset.sum_add_distrib]; rw [h2, h3]; ring
      rw [h1, h23]; ring
    rw [hquad]
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · simp; exact hg00'
    · have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have hm1 : (1 - s) ^ 2 * g 0 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hg00'.le
      have hm2 : 2 * (1 - s) * s * ∑ j : Fin 4, g 0 j * v j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv_fut.le
      have hm3 : s ^ 2 * Matrix.toBilin' g (fun a => v a) (fun a => v a) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hsp) hv_tl
      linarith
  have hw_fut : ∑ j : Fin 4, g 0 j * w j < 0 := by
    simp_rw [hwe, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 4, g 0 j * ((1 - s) * if j = 0 then 1 else 0) = (1 - s) * g 0 0 := by
      rw [Finset.sum_eq_single 0]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have h2 : ∑ j : Fin 4, g 0 j * (s * v j) = s * ∑ j : Fin 4, g 0 j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · simp; exact hg00'
    · nlinarith [hg00', hv_fut, sub_nonneg.2 hs.2, hsp]
  have hw_pair : ∑ a : Fin 4, ∑ b : Fin 4, g a b * ξ a * w b = f s := by
    simp_rw [hwe]
    have ht (a b : Fin 4) : g a b * ξ a * ((1 - s) * (if b = 0 then 1 else 0) + s * v b) =
        (1 - s) * (if b = 0 then g a b * ξ a else 0) + s * (g a b * ξ a * v b) := by split_ifs <;> ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ a : Fin 4, ∑ b : Fin 4, (if b = 0 then g a b * ξ a else 0) = ∑ j : Fin 4, g 0 j * ξ j := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym j 0]
    rw [h1]
  exact hne_zero w hw_tl hw_fut (hw_pair.trans (by dsimp only [f] at hfs; exact hfs))

/-- Near any point `y*` of the zero set of the Gauss-lemma hyperboloid `φ`, the
directional derivative `dφ(v)` is strictly positive on every future timelike vector. -/
private lemma hyperboloid_deriv_pos_nhd {g gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Vec4} (oU : IsOpen U) {yStar : Vec4} (hyStar : yStar ∈ U)
    (hg_cont : ∀ a b, ContinuousOn (fun y => g y a b) U)
    (hinv_cont : ∀ a b, ContinuousOn (fun y => gInv y a b) U)
    (hinv : ∀ y ∈ U, g y * gInv y = 1)
    (hg_sym : ∀ y ∈ U, (g y).IsSymm)
    (hinv_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |g y i j - minkowskiMat i j| ≤ 1 / 64)
    (hclose_inv : ∀ y ∈ U, ∀ i j : Fin 4, |gInv y i j - minkowskiMat i j| ≤ 1 / 64)
    (hgauss : ∀ w : Fin 4 → ℝ,
      Matrix.toBilin' (g yStar) (fun a => yStar a) w = Matrix.toBilin' minkowskiMat (fun a => yStar a) w)
    {c τ : ℝ} (hc : 0 < c) (hτ_def : τ ^ 2 = (121 / 100 : ℝ) * c) (hy_neg : yStar 0 < τ)
    (hφ0 : (∑ i : Fin 3, (yStar i.succ) ^ 2) - (yStar 0 - τ) ^ 2 + c = 0) :
    let φ : Vec4 → ℝ := fun z => (∑ i : Fin 3, (z i.succ) ^ 2) - (z 0 - τ) ^ 2 + c
    ∃ δ > 0, ∀ y ∈ Metric.ball yStar δ ∩ U, ∀ v : Vec4,
      Matrix.toBilin' (g y) (fun i => v i) (fun i => v i) < 0 →
      ∑ j : Fin 4, g y 0 j * v j < 0 →
      0 < ∑ a : Fin 4, chartJet φ y a * v a := by
  intro φ
  have hpd_eq (y : Vec4) (a : Fin 4) :
      chartJet φ y a = if a = 0 then -2 * (y 0 - τ) else 2 * y a := by
    have hf : HasFDerivAt φ
        (∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ) -
          (2 * (y 0 - τ)) • (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ)) y := by
      have hsp : HasFDerivAt (fun z : Vec4 => ∑ i : Fin 3, (z i.succ) ^ 2)
          (∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) y := by
        have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ =>
          ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
        refine h.congr_fderiv ?_
        ext v; simp only [sum_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        exact Finset.sum_congr rfl fun i _ => by norm_num
      have htm : HasFDerivAt (fun z : Vec4 => (z 0 - τ) ^ 2)
          ((2 * (y 0 - τ)) • (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ)) y := by
        have hsub := ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const τ
        refine (hsub.pow 2).congr_fderiv ?_
        ext v; simp [pow_one]
      exact (hsp.sub htm).add_const c
    unfold chartJet
    rw [hf.fderiv]
    by_cases ha : a = 0
    · subst ha; simp [EuclideanSpace.single, Fin.succ_ne_zero]
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 ha
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
  have hg00 : |gInv yStar 0 0 + 1| ≤ 1 / 4 := by
    have h := hclose_inv yStar hyStar 0 0; simp [minkowskiMat_entry] at h; linarith
  obtain ⟨hpd0, hgrad_neg⟩ := exact_hyperboloid_spacelike
    (hinv yStar hyStar) (hg_sym yStar hyStar) (hinv_sym yStar hyStar) hgauss hg00 hc hτ_def hy_neg hφ0
  let ξ (y : Vec4) : Vec4 := WithLp.toLp 2 (fun a => -∑ b : Fin 4, gInv y a b * chartJet φ y b)
  have hpair_ξ (y : Vec4) (hy : y ∈ U) (w : Vec4) :
      ∑ a : Fin 4, ∑ b : Fin 4, g y a b * ξ y a * w b = -∑ b : Fin 4, chartJet φ y b * w b := by
    have hcol (b : Fin 4) : ∑ a : Fin 4, g y a b * ξ y a = -chartJet φ y b := by
      calc ∑ a : Fin 4, g y a b * ξ y a
          = -∑ a : Fin 4, ∑ k : Fin 4, g y b a * gInv y a k * chartJet φ y k := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
            have hsy : g y a b = g y b a := by
              simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun (hg_sym y hy) b) a
            change g y a b * (-∑ k : Fin 4, gInv y a k * chartJet φ y k) = _
            rw [hsy, mul_neg, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = -∑ k : Fin 4, (g y * gInv y) b k * chartJet φ y k := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply, Finset.sum_mul]
        _ = -chartJet φ y b := by rw [hinv y hy]; simp [Matrix.one_apply]
    calc ∑ a : Fin 4, ∑ b : Fin 4, g y a b * ξ y a * w b
        = ∑ b : Fin 4, (∑ a : Fin 4, g y a b * ξ y a) * w b := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      _ = -∑ b : Fin 4, chartJet φ y b * w b := by simp_rw [hcol, neg_mul, Finset.sum_neg_distrib]
  have hξ_tl_star : Matrix.toBilin' (g yStar) (fun a => ξ yStar a) (fun a => ξ yStar a) < 0 := by
    have h := hpair_ξ yStar hyStar (ξ yStar)
    have hr : -∑ b : Fin 4, chartJet φ yStar b * ξ yStar b =
        Matrix.toBilin' (gInv yStar) (fun a => chartJet φ yStar a) (fun a => chartJet φ yStar a) := by
      simp only [Matrix.toBilin'_apply]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      change -(chartJet φ yStar b * (-∑ k : Fin 4, gInv yStar b k * chartJet φ yStar k)) = _
      rw [mul_neg, neg_neg, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Matrix.toBilin'_apply]
    have hsw : ∑ a : Fin 4, ∑ b : Fin 4, ξ yStar a * g yStar a b * ξ yStar b = ∑ a : Fin 4, ∑ b : Fin 4, g yStar a b * ξ yStar a * ξ yStar b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsw]
    rw [h, hr]; exact hgrad_neg
  have hξ_fut_star : ∑ j : Fin 4, g yStar 0 j * ξ yStar j < 0 := by
    have h := hpair_ξ yStar hyStar (EuclideanSpace.single 0 1)
    have hl : ∑ a : Fin 4, ∑ b : Fin 4, g yStar a b * ξ yStar a * (EuclideanSpace.single 0 (1 : ℝ)) b =
        ∑ j : Fin 4, g yStar 0 j * ξ yStar j := by
      have h1 : ∀ a : Fin 4, ∑ b : Fin 4, g yStar a b * ξ yStar a * (EuclideanSpace.single 0 (1 : ℝ)) b =
          g yStar a 0 * ξ yStar a := fun a => by
        rw [Finset.sum_eq_single 0]
        · simp [EuclideanSpace.single]
        · intro b _ hb; simp [EuclideanSpace.single, hb]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      simp_rw [h1]; refine Finset.sum_congr rfl fun j _ => ?_
      have hsy : g yStar j 0 = g yStar 0 j := by
        simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun (hg_sym yStar hyStar) 0) j
      rw [hsy]
    have hr : -∑ b : Fin 4, chartJet φ yStar b * (EuclideanSpace.single 0 (1 : ℝ)) b =
        -chartJet φ yStar 0 := by
      congr 1; rw [Finset.sum_eq_single 0]
      · simp [EuclideanSpace.single]
      · intro b _ hb; simp [EuclideanSpace.single, hb]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    linarith [h, hl, hr, hpd0]
  have hpd_cont (b : Fin 4) : Continuous (fun y => chartJet φ y b) := by
    have heq : (fun y => chartJet φ y b) = fun y => if b = 0 then -2 * (y 0 - τ) else 2 * y b :=
      funext fun y => hpd_eq y b
    rw [heq]; split_ifs
    · exact continuous_const.mul ((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const)
    · exact continuous_const.mul (EuclideanSpace.proj b).continuous
  have hξ_cont (a : Fin 4) : ContinuousAt (fun y => ξ y a) yStar := by
    change ContinuousAt (fun y => -∑ b : Fin 4, gInv y a b * chartJet φ y b) yStar
    exact (tendsto_finsetSum _ fun b _ =>
      ((hinv_cont a b).continuousAt (oU.mem_nhds hyStar)).mul (hpd_cont b).continuousAt).neg
  have hq_cont : ContinuousAt (fun y => Matrix.toBilin' (g y) (fun a => ξ y a) (fun a => ξ y a)) yStar := by
    simp only [Matrix.toBilin'_apply]
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((hξ_cont a).mul ((hg_cont a b).continuousAt (oU.mem_nhds hyStar))).mul (hξ_cont b)
  have hf_cont : ContinuousAt (fun y => ∑ j : Fin 4, g y 0 j * ξ y j) yStar :=
    tendsto_finsetSum _ fun j _ => ((hg_cont 0 j).continuousAt (oU.mem_nhds hyStar)).mul (hξ_cont j)
  have hev : ∀ᶠ y in 𝓝 yStar, Matrix.toBilin' (g y) (fun a => ξ y a) (fun a => ξ y a) < 0 ∧
      ∑ j : Fin 4, g y 0 j * ξ y j < 0 :=
    Filter.inter_mem (hq_cont.eventually (gt_mem_nhds hξ_tl_star)) (hf_cont.eventually (gt_mem_nhds hξ_fut_star))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨δ, hδ, fun y ⟨hyB, hyU⟩ v hv_tl hv_fut => ?_⟩
  obtain ⟨hξtl, hξfut⟩ := hball hyB
  have hpair := timelike_pair_neg_of_close (hg_sym y hyU) (hclose y hyU) hξtl hξfut hv_tl hv_fut
  linarith [hpair_ξ y hyU v, hpair]

end HyperboloidCausality

section CapExtension

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]

/-- Extract the coordinate representation of a tangent vector in an inverse-chart map `exp`. -/
private lemma metricMatInChart_quad {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (exp : OpenPartialHomeomorph Vec4 M)
    (hexp_atlas : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    {y : Vec4} (hy : y ∈ exp.source) (u v : TangentSpace 𝓘(ℝ, Vec4) (exp y)) :
    let cu : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y) u
    let cv : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y) v
    G.form (exp y) u v =
      ∑ i : Fin 4, ∑ j : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cu i * cv j := by
  intro cu cv
  have hA := AtlasChart.deriv_invertible exp.symm hexp_atlas (exp.map_source hy)
  have hu_eq : u = (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y)).inverse cu :=
    (hA.inverse_apply_self u).symm
  have hv_eq : v = (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y)).inverse cv :=
    (hA.inverse_apply_self v).symm
  have hcu_sum : cu = ∑ i : Fin 4, cu i • EuclideanSpace.single i (1 : ℝ) :=
    WithLp.ofLp_injective 2 (funext fun k => by simp [EuclideanSpace.single, Pi.single_apply])
  have hcv_sum : cv = ∑ j : Fin 4, cv j • EuclideanSpace.single j (1 : ℝ) :=
    WithLp.ofLp_injective 2 (funext fun k => by simp [EuclideanSpace.single, Pi.single_apply])
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm y
  have hB : G.form (exp y) u v = B cu cv := by
    rw [hu_eq, hv_eq]; rfl
  rw [hB]; conv_lhs => rw [hcu_sum, hcv_sum]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change cv j * (cu i * metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j) = _
  ring

/-- Along a smooth future timelike curve inside the image of a framed chart `exp`,
the coordinate time `y 0` is strictly increasing and the spatial speed is `< 2`. -/
private lemma curve_coord_bounds {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation G}
    {exp : OpenPartialHomeomorph Vec4 M} {U : Set Vec4}
    (hexp_atlas : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hU_sub : U ⊆ exp.source)
    (hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4,
      |metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j - minkowskiMat i j| ≤ 1 / 64)
    (hfut0 : ∀ y ∈ U, T.FutureTimelikeAt (exp y)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)))
    {J : Set ℝ} (oJ : IsOpen J) {γ : ℝ → M}
    (hγ_in : ∀ t ∈ J, γ t ∈ exp '' U)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J)
    (hγ_ft : ∀ t ∈ J, T.FutureTimelikeAt (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)) :
    let yc : ℝ → Vec4 := fun t => exp.symm (γ t)
    ∀ t ∈ J,
      HasDerivAt (fun s => yc s 0) (deriv (fun s => yc s 0) t) t ∧
      HasDerivAt (fun s => (splitChart (yc s)).2) (deriv (fun s => (splitChart (yc s)).2) t) t ∧
      0 < deriv (fun s => yc s 0) t ∧
      ‖deriv (fun s => (splitChart (yc s)).2) t‖ < 2 * deriv (fun s => yc s 0) t ∧
      Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm (yc t))
        (fun i => (fderiv ℝ yc t (1 : ℝ)) i) (fun i => (fderiv ℝ yc t (1 : ℝ)) i) < 0 ∧
      ∑ j : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm (yc t) 0 j *
        (fderiv ℝ yc t (1 : ℝ)) j < 0 ∧
      (∀ i : Fin 4, deriv (fun s => yc s i) t = (fderiv ℝ yc t (1 : ℝ)) i) := by
  intro yc t ht
  obtain ⟨y, hyU, hyγ⟩ := hγ_in t ht
  have hy_eq : yc t = y := by change exp.symm (γ t) = y; rw [← hyγ]; exact exp.left_inv (hU_sub hyU)
  have hγ_src : γ t ∈ exp.symm.source := hyγ ▸ exp.map_source (hU_sub hyU)
  have hsym_sm : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp.symm : M → Vec4) (γ t) :=
    contMDiffAt_of_mem_maximalAtlas hexp_atlas hγ_src
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ t := hγ_sm.contMDiffAt (oJ.mem_nhds ht)
  have hyc_d : DifferentiableAt ℝ yc t :=
    (hsym_sm.comp t hγ_at).mdifferentiableAt (by simp) |>.differentiableAt
  let cv : Vec4 := fderiv ℝ yc t (1 : ℝ)
  have hcv_eq : cv = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (γ t)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) yc t (1 : ℝ) = cv := by rw [mfderiv_eq_fderiv]; rfl
    rw [← h1]
    exact mfderiv_comp_apply t (hsym_sm.mdifferentiableAt (by simp)) (hγ_at.mdifferentiableAt (by simp)) (1 : ℝ)
  have he0_eq : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    have hev : (exp.symm : M → Vec4) ∘ (exp : Vec4 → M) =ᶠ[𝓝 y] _root_.id :=
      Filter.mem_of_superset (exp.open_source.mem_nhds (hU_sub hyU)) fun z hz => exp.left_inv hz
    have hde := (hsm.contMDiffAt (exp.open_source.mem_nhds (hU_sub hyU))).mdifferentiableAt (by simp)
    have hds := (contMDiffAt_of_mem_maximalAtlas hexp_atlas (exp.map_source (hU_sub hyU))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply y hds hde (EuclideanSpace.single 0 (1 : ℝ))
    rw [← hcomp]
    have hm := congrArg (fun L => L (EuclideanSpace.single 0 (1 : ℝ))) (hev.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
    rw [mfderiv_id] at hm; exact hm
  have hft := hγ_ft t ht
  have hquad_v : Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => cv i) (fun i => cv i) < 0 := by
    let v_y : TangentSpace 𝓘(ℝ, Vec4) (exp y) := curveVelocity (I := 𝓘(ℝ, Vec4)) γ t
    have hq := metricMatInChart_quad G exp hexp_atlas (hU_sub hyU) v_y v_y
    have hcv' : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y) v_y : Vec4) = cv := by
      have : ∀ {p₁ p₂ : M} (hp : p₁ = p₂) (u : TangentSpace 𝓘(ℝ, Vec4) p₁),
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) p₁ u : Vec4) =
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) p₂ u := by
        rintro _ _ rfl _; rfl
      exact (this hyγ _).trans hcv_eq.symm
    have hG_eq : G.form (exp y) v_y v_y = G.form (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) := by
      have : ∀ {p₁ p₂ : M} (hp : p₁ = p₂) (u : Vec4), G.form p₁ u u = G.form p₂ u u := by rintro _ _ rfl _; rfl
      exact this hyγ _
    rw [hcv'] at hq
    rw [Matrix.toBilin'_apply]
    have hsw : ∑ i, ∑ j, cv i * metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv j =
        ∑ i, ∑ j, metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i * cv j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsw, ← hq, hG_eq]; exact hft.1
  have hfut_v : ∑ j : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 j * cv j < 0 := by
    let v_y : TangentSpace 𝓘(ℝ, Vec4) (exp y) := curveVelocity (I := 𝓘(ℝ, Vec4)) γ t
    have h0f := hfut0 y hyU
    have he0_quad : Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y)
        (fun i => (EuclideanSpace.single 0 (1 : ℝ)) i) (fun i => (EuclideanSpace.single 0 (1 : ℝ)) i) < 0 := by
      have hq := metricMatInChart_quad G exp hexp_atlas (hU_sub hyU)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1))
      rw [he0_eq] at hq
      rw [Matrix.toBilin'_apply]
      have hsw : ∑ i, ∑ j, (EuclideanSpace.single 0 (1 : ℝ)) i * metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * (EuclideanSpace.single 0 (1 : ℝ)) j =
          ∑ i, ∑ j, metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * (EuclideanSpace.single 0 (1 : ℝ)) i * (EuclideanSpace.single 0 (1 : ℝ)) j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsw, ← hq]; exact h0f.1
    have hcast_eq : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) (exp y) v_y : Vec4) = cv := by
      have : ∀ {p₁ p₂ : M} (hp : p₁ = p₂) (u : Vec4),
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) p₁ u : Vec4) =
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp.symm : M → Vec4) p₂ u := by
        rintro _ _ rfl _; rfl
      exact (this hyγ _).trans hcv_eq.symm
    have hpair_neg : G.form (exp y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) v_y < 0 := by
      have hft_y : T.FutureTimelikeAt (exp y) v_y := by
        have : ∀ {p₁ p₂ : M} (hp : p₁ = p₂) (u : Vec4),
            T.FutureTimelikeAt p₂ u → T.FutureTimelikeAt p₁ u := by rintro _ _ rfl _; exact id
        exact this hyγ _ hft
      have hnp := G.future_pair_nonpos (T.timelike (exp y)) ⟨h0f.1.le, h0f.2.le⟩ ⟨hft_y.1.le, hft_y.2.le⟩
      rcases lt_or_eq_of_le hnp with hlt | heq0
      · exact hlt
      · exfalso
        have h01 := metricMatInChart_quad G exp hexp_atlas (hU_sub hyU)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) v_y
        rw [he0_eq, hcast_eq, heq0] at h01
        have h01' : ∑ j : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 j * cv j = 0 := by
          dsimp only at h01
          rw [Finset.sum_eq_single 0] at h01
          · simpa [EuclideanSpace.single] using h01.symm
          · intro i _ hi; simp [EuclideanSpace.single, hi]
          · intro h; exact absurd (Finset.mem_univ 0) h
        have hcv0_ne : cv 0 ≠ 0 := fun hcz => by
          have := spatial_nonneg_of_close (hclose y hyU) hcz; linarith
        let w : Vec4 := cv - cv 0 • EuclideanSpace.single 0 1
        have hw_nn := spatial_nonneg_of_close (hclose y hyU) (z := w) (by simp [w, EuclideanSpace.single])
        have hg00_neg : metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 0 < 0 := by
          have h := (abs_le.1 (hclose y hyU 0 0)).2; simp [minkowskiMat_entry] at h; linarith
        have hsym_m := metricMatInChart_symm G.toPseudoRiemannianMetric exp.symm y
        have hw_eq : Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => w i) (fun i => w i) =
            Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => cv i) (fun i => cv i) +
            (cv 0) ^ 2 * metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 0 := by
          simp only [Matrix.toBilin'_apply]
          have hwi (i : Fin 4) : w i = cv i - cv 0 * (if i = 0 then 1 else 0) := by
            simp [w, EuclideanSpace.single]
          simp_rw [hwi]
          have ht' (i j : Fin 4) : metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j *
              (cv i - cv 0 * if i = 0 then 1 else 0) * (cv j - cv 0 * if j = 0 then 1 else 0) =
              metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i * cv j -
              cv 0 * ((if i = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv j else 0) +
                      (if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i else 0)) +
              (cv 0) ^ 2 * (if i = 0 then if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j else 0 else 0) := by
            split_ifs <;> ring
          have hsw (u : Fin 4 → ℝ) : ∑ i : Fin 4, ∑ j : Fin 4, u i * metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * u j =
              ∑ i : Fin 4, ∑ j : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * u i * u j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hsw, hsw]
          simp_rw [ht', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hs1 : ∑ i : Fin 4, ∑ j : Fin 4, (if i = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv j else 0) = 0 := by
            simp [h01']
          have hs2 : ∑ i : Fin 4, ∑ j : Fin 4, (if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i else 0) = 0 := by
            rw [Finset.sum_comm]
            have : ∑ j : Fin 4, ∑ i : Fin 4, (if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i else 0) =
                ∑ i : Fin 4, metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 i * cv i := by
              rw [Finset.sum_eq_single 0]
              · refine Finset.sum_congr rfl fun i _ => ?_
                have hsy : metricMatInChart G.toPseudoRiemannianMetric exp.symm y i 0 =
                    metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 i := by
                  simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hsym_m 0) i
                simp [hsy]
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ 0) h
            rw [this, h01']
          have hs3 : ∑ i : Fin 4, ∑ j : Fin 4, (if i = 0 then if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j else 0 else 0) =
              metricMatInChart G.toPseudoRiemannianMetric exp.symm y 0 0 := by simp
          have hs12 : ∑ i : Fin 4, ∑ j : Fin 4,
              ((if i = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv j else 0) +
               (if j = 0 then metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j * cv i else 0)) = 0 := by
            simp_rw [Finset.sum_add_distrib]; rw [hs1, hs2]; ring
          rw [hs12, hs3]; ring
        nlinarith [hw_nn, hw_eq, hquad_v, hg00_neg, sq_pos_of_ne_zero hcv0_ne]
    have h01 := metricMatInChart_quad G exp hexp_atlas (hU_sub hyU)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) v_y
    rw [he0_eq, hcast_eq] at h01
    dsimp only at h01
    rw [Finset.sum_eq_single 0] at h01
    · simpa [EuclideanSpace.single] using h01.symm.trans_lt hpair_neg
    · intro i _ hi; simp [EuclideanSpace.single, hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  obtain ⟨hpos, hsp⟩ := time_pos_and_speed_of_close (hclose y hyU) hquad_v hfut_v
  have hproji (i : Fin 4) : HasDerivAt (fun s => yc s i) (cv i) t :=
    (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hyc_d.hasFDerivAt.hasDerivAt
  let spL : Vec4 →L[ℝ] Vec3 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).toLinearMap)).toContinuousLinearMap
  have hprojs : HasDerivAt (fun s => (splitChart (yc s)).2) (spL cv) t :=
    spL.hasFDerivAt.comp_hasDerivAt t hyc_d.hasFDerivAt.hasDerivAt
  rw [hy_eq]
  refine ⟨(hproji 0).deriv ▸ hproji 0, hprojs.deriv ▸ hprojs, ?_, ?_, hquad_v, hfut_v, fun i => (hproji i).deriv⟩
  · rw [(hproji 0).deriv]; exact hpos
  · rw [hprojs.deriv, (hproji 0).deriv]; exact hsp

/-- Adding a precompact open spacelike-hyperboloid cap `W ⊆ I⁺(A)` whose entire bottom
face lies in `U` preserves `IsCauchyOn A`. -/
theorem isCauchyOn_union_hyperboloid_cap {M : Type uM} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {G : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation G}
    (strong : T.StronglyCausal) (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A U W : Set M} (hA : CauchySplitting.Achronal T A) (hC_all : T.IsCauchyOn A univ)
    (oU : IsOpen U) (hCU : T.IsCauchyOn A U) (_oW : IsOpen W)
    {exp : OpenPartialHomeomorph Vec4 M} {ε τ c R : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hτ_ε : τ < ε / 2) (hc : 0 < c)
    (hτ_def : τ ^ 2 = (121 / 100 : ℝ) * c) (hR : ε + τ < R)
    (hexp_atlas : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source)
    (hK_sub : {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆ exp.source)
    (hK_open : ∃ U₀ : Set Vec4, IsOpen U₀ ∧ U₀ ⊆ exp.source ∧
      {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆ U₀ ∧
      (∀ y ∈ U₀, ∀ i j : Fin 4, |metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
      (∀ y ∈ U₀, ∀ i j : Fin 4, |(metricMatInChart G.toPseudoRiemannianMetric exp.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
      (∀ y ∈ U₀, T.FutureTimelikeAt (exp y) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1))))
    (hW_eq : W = exp '' {y : Vec4 | y 0 ∈ Ioo (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c < 0})
    (hbot : exp '' {y : Vec4 | y 0 = -ε ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (-ε - τ) ^ 2 + c ≤ 0} ⊆ U)
    (hgauss : ∀ y ∈ {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0},
      ∀ w : Fin 4 → ℝ, Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => y i) w =
        Matrix.toBilin' minkowskiMat (fun i => y i) w) :
    T.IsCauchyOn A (U ∪ W) := by
  obtain ⟨U₀, oU₀, hU₀_sub, hK_U₀, hclose, hclose_inv, hfut0⟩ := hK_open
  let φ (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c
  let K : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ φ y ≤ 0}
  let Sφ : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε) (τ / 2) ∧ φ y < 0}
  have hK_cpt : IsCompact K := by
    have hsub : K ⊆ Metric.closedBall (0 : Vec4) (ε + τ + R) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have ht : |y 0| ≤ ε := abs_le.2 ⟨hy.1.1, by linarith [hy.1.2, hτ_ε]⟩
      have hsp_sq : ∑ i : Fin 3, (y i.succ) ^ 2 ≤ (ε + τ) ^ 2 := by
        have h1 : (y 0 - τ) ^ 2 ≤ (ε + τ) ^ 2 := by nlinarith [hy.1.1, hy.1.2, hε, hτ, hτ_ε]
        linarith [hy.2, hc, h1]
      have hsq : ‖y‖ ^ 2 ≤ (ε + τ + R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp_rw [Real.norm_eq_abs, sq_abs]
        have : (y 0) ^ 2 ≤ ε ^ 2 := by nlinarith [abs_le.1 ht]
        nlinarith [this, hsp_sq, hε, hτ, hR]
      nlinarith [norm_nonneg y, hε, hτ, hR, hsq]
    have hcl : IsClosed K :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
        (isClosed_Iic.preimage (((continuous_finsetSum _ fun i _ =>
          ((EuclideanSpace.proj i.succ).continuous.pow 2)).sub
          (((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).pow 2)).add continuous_const))
    exact (isCompact_closedBall (0 : Vec4) (ε + τ + R)).of_isClosed_subset hcl hsub
  refine ⟨hCU.1.trans subset_union_left, ?_⟩
  intro J hJne oJ ordJ γ htim hinto hfree
  by_cases hexU : ∃ t ∈ J, γ t ∈ U
  · obtain ⟨t₀, ht₀, hmemU⟩ := hexU
    have hhit : ∃ r ∈ J, γ r ∈ A := by
      rcases mem_or_chronological_of_cauchy strong hC_all (γ t₀) with hA0 | hF0 | hP0
      · exact ⟨t₀, ht₀, hA0⟩
      · by_contra hno; push Not at hno
        let Jp : Set ℝ := {s ∈ J | s ≤ t₀}
        have hJp_ne : Nonempty Jp := ⟨⟨t₀, ht₀, le_rfl⟩⟩
        have hJp_in : ∀ s : Jp, γ s.1 ∈ T.causalPast {γ t₀} ∩ T.causalFuture A := fun s => by
          have hcau : T.Causal (γ s.1) (γ t₀) := by
            rcases eq_or_lt_of_le s.2.2 with heq | hlt
            · rw [heq]; exact Relation.ReflTransGen.refl
            · exact (chron_of_futureTimelikeOn oJ ordJ htim s.2.1 ht₀ hlt).causal
          refine ⟨⟨γ t₀, mem_singleton _, hcau⟩, ?_⟩
          rcases mem_or_chronological_of_cauchy strong hC_all (γ s.1) with hsA | hsF | hsP
          · exact (hno s.1 s.2.1 hsA).elim
          · exact let ⟨a, ha, has⟩ := hsF; ⟨a, ha, has.causal⟩
          · exfalso
            have hIcc_J : Icc s.1 t₀ ⊆ J := ordJ.out s.2.1 ht₀
            have hcont : ContinuousOn γ (Icc s.1 t₀) := htim.1.continuousOn.mono hIcc_J
            have ho1 : IsOpen ((Subtype.val : Icc s.1 t₀ → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalPast A)) :=
              (T.isOpen_chronologicalPast A).preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
            have ho2 : IsOpen ((Subtype.val : Icc s.1 t₀ → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalFuture A)) :=
              (T.isOpen_chronologicalFuture A).preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
            have : ConnectedSpace (Icc s.1 t₀) := Subtype.connectedSpace (isConnected_Icc s.2.2)
            have hcov : univ ⊆ ((Subtype.val : Icc s.1 t₀ → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalPast A)) ∪
                ((Subtype.val : Icc s.1 t₀ → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalFuture A)) := fun r _ => by
              rcases mem_or_chronological_of_cauchy strong hC_all (γ r.1) with hrA | hrF | hrP
              · exact (hno r.1 (hIcc_J r.2) hrA).elim
              · exact Or.inr hrF
              · exact Or.inl hrP
            obtain ⟨r, _, hr1, hr2⟩ := isPreconnected_univ _ _ ho1 ho2 hcov
              ⟨⟨s.1, ⟨le_rfl, s.2.2⟩⟩, mem_univ _, hsP⟩ ⟨⟨t₀, ⟨s.2.2, le_rfl⟩⟩, mem_univ _, hF0⟩
            exact disjoint_left.1 (disjoint_chronologicalFuture_past hA) hr2 hr1
        have hcpt := isCompact_causalPast_inter_cauchyFuture T strong compact hA hC_all (γ t₀)
        have hfreq : ∃ᶠ s : Jp in atBot, γ s.1 ∈ T.causalPast {γ t₀} ∩ T.causalFuture A :=
          Eventually.frequently (Eventually.of_forall hJp_in)
        obtain ⟨x, hxK, hxCl⟩ := hcpt.exists_mapClusterPt_of_frequently hfreq
        have hxU : x ∈ U := causalPast_inter_cauchyFuture_subset strong compact hA hC_all oU hCU hmemU hxK.2 (by obtain ⟨_, hmem, hc⟩ := hxK.1; rwa [mem_singleton_iff.1 hmem] at hc)
        have hmono_c : ∀ {a b : Jp}, a ≤ b → T.Causal (γ a.1) (γ b.1) := fun {a b} hab => by
          rcases eq_or_lt_of_le (show a.1 ≤ b.1 from hab) with heq | hlt
          · rw [heq]; exact Relation.ReflTransGen.refl
          · exact (chron_of_futureTimelikeOn oJ ordJ htim a.2.1 b.2.1 hlt).causal
        have hlim := GeodesicExponential.stronglyCausal_past_cluster_endpoint strong hmono_c hxCl
        have : Nonempty J := hJne.to_subtype
        refine (hfree x (Or.inl hxU)).1 (tendsto_def.2 fun V hV => ?_)
        obtain ⟨s, hs⟩ := eventually_atBot.1 (hlim.eventually hV)
        exact eventually_atBot.2 ⟨⟨s.1, s.2.1⟩, fun r hr => hs ⟨r.1, r.2, (show r.1 ≤ s.1 from hr).trans s.2.2⟩ hr⟩
      · by_contra hno; push Not at hno
        let Jf : Set ℝ := {s ∈ J | t₀ ≤ s}
        have hJf_ne : Nonempty Jf := ⟨⟨t₀, ht₀, le_rfl⟩⟩
        have hJf_in : ∀ s : Jf, γ s.1 ∈ T.causalFuture {γ t₀} ∩ T.causalPast A := fun s => by
          have hcau : T.Causal (γ t₀) (γ s.1) := by
            rcases eq_or_lt_of_le s.2.2 with heq | hlt
            · rw [← heq]; exact Relation.ReflTransGen.refl
            · exact (chron_of_futureTimelikeOn oJ ordJ htim ht₀ s.2.1 hlt).causal
          refine ⟨⟨γ t₀, mem_singleton _, hcau⟩, ?_⟩
          rcases mem_or_chronological_of_cauchy strong hC_all (γ s.1) with hsA | hsF | hsP
          · exact (hno s.1 s.2.1 hsA).elim
          · exfalso
            have hIcc_J : Icc t₀ s.1 ⊆ J := ordJ.out ht₀ s.2.1
            have hcont : ContinuousOn γ (Icc t₀ s.1) := htim.1.continuousOn.mono hIcc_J
            have ho1 : IsOpen ((Subtype.val : Icc t₀ s.1 → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalPast A)) :=
              (T.isOpen_chronologicalPast A).preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
            have ho2 : IsOpen ((Subtype.val : Icc t₀ s.1 → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalFuture A)) :=
              (T.isOpen_chronologicalFuture A).preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
            have : ConnectedSpace (Icc t₀ s.1) := Subtype.connectedSpace (isConnected_Icc s.2.2)
            have hcov : univ ⊆ ((Subtype.val : Icc t₀ s.1 → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalPast A)) ∪
                ((Subtype.val : Icc t₀ s.1 → ℝ) ⁻¹' (γ ⁻¹' T.chronologicalFuture A)) := fun r _ => by
              rcases mem_or_chronological_of_cauchy strong hC_all (γ r.1) with hrA | hrF | hrP
              · exact (hno r.1 (hIcc_J r.2) hrA).elim
              · exact Or.inr hrF
              · exact Or.inl hrP
            obtain ⟨r, _, hr1, hr2⟩ := isPreconnected_univ _ _ ho1 ho2 hcov
              ⟨⟨t₀, ⟨le_rfl, s.2.2⟩⟩, mem_univ _, hP0⟩ ⟨⟨s.1, ⟨s.2.2, le_rfl⟩⟩, mem_univ _, hsF⟩
            exact disjoint_left.1 (disjoint_chronologicalFuture_past hA) hr2 hr1
          · exact let ⟨a, ha, hsa⟩ := hsP; ⟨a, ha, hsa.causal⟩
        have hcpt := isCompact_causalFuture_inter_cauchyPast T strong compact hA hC_all (γ t₀)
        have hfreq : ∃ᶠ s : Jf in atTop, γ s.1 ∈ T.causalFuture {γ t₀} ∩ T.causalPast A :=
          Eventually.frequently (Eventually.of_forall hJf_in)
        obtain ⟨x, hxK, hxCl⟩ := hcpt.exists_mapClusterPt_of_frequently hfreq
        have hxU : x ∈ U := causalFuture_inter_cauchyPast_subset strong compact hA hC_all oU hCU hmemU hxK.2 (by obtain ⟨_, hmem, hc⟩ := hxK.1; rwa [mem_singleton_iff.1 hmem] at hc)
        have hmono_c : ∀ {a b : Jf}, a ≤ b → T.Causal (γ a.1) (γ b.1) := fun {a b} hab => by
          rcases eq_or_lt_of_le (show a.1 ≤ b.1 from hab) with heq | hlt
          · rw [heq]; exact Relation.ReflTransGen.refl
          · exact (chron_of_futureTimelikeOn oJ ordJ htim a.2.1 b.2.1 hlt).causal
        have hlim := GeodesicExponential.stronglyCausal_future_cluster_endpoint strong hmono_c hxCl
        have : Nonempty J := hJne.to_subtype
        refine (hfree x (Or.inl hxU)).2 (tendsto_def.2 fun V hV => ?_)
        obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim.eventually hV)
        exact eventually_atTop.2 ⟨⟨s.1, s.2.1⟩, fun r hr => hs ⟨r.1, r.2, s.2.2.trans (show s.1 ≤ r.1 from hr)⟩ hr⟩
    obtain ⟨r, hr, hrA⟩ := hhit
    refine ⟨r, ⟨hr, hrA⟩, fun s ⟨hsJ, hsA⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hA _ hsA _ hrA (chron_of_futureTimelikeOn oJ ordJ htim hsJ hr hlt)
    · exact hA _ hrA _ hsA (chron_of_futureTimelikeOn oJ ordJ htim hr hsJ hgt)
  · push Not at hexU
    exfalso
    have hγ_Sφ : ∀ t ∈ J, γ t ∈ exp '' Sφ := fun t ht => hW_eq ▸ (hinto ht).resolve_left (hexU t ht)
    have hγ_U₀ : ∀ t ∈ J, γ t ∈ exp '' U₀ := fun t ht => by
      obtain ⟨y, hy, hyγ⟩ := hγ_Sφ t ht
      exact ⟨y, hK_U₀ ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩, hyγ⟩
    let yc : ℝ → Vec4 := fun t => exp.symm (γ t)
    have hyc_Sφ : ∀ t ∈ J, yc t ∈ Sφ := fun t ht => by
      obtain ⟨y, hy, hyγ⟩ := hγ_Sφ t ht
      change exp.symm (γ t) ∈ Sφ
      rw [← hyγ, exp.left_inv (hK_sub ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩)]; exact hy
    have hyc_K : ∀ t ∈ J, yc t ∈ K := fun t ht =>
      ⟨⟨(hyc_Sφ t ht).1.1.le, (hyc_Sφ t ht).1.2.le⟩, (hyc_Sφ t ht).2.le⟩
    have hcb := curve_coord_bounds hexp_atlas hU₀_sub hsm hclose hfut0 oJ hγ_U₀ htim.1 htim.2
    have hmono_t : Monotone (fun s : J => yc s.1 0 + ε) := fun a b hab => by
      have hsm_t : StrictMonoOn (fun s => yc s 0) J :=
        strictMonoOn_of_deriv_pos ordJ.convex
          (fun s hs => (hcb s hs).1.continuousAt.continuousWithinAt)
          (fun s hs => (hcb s (interior_subset hs)).2.2.1)
      have := hsm_t.monotoneOn a.2 b.2 hab; linarith
    have hspeed : ∀ a b : J, a ≤ b → ‖(splitChart (yc b.1)).2 - (splitChart (yc a.1)).2‖ ≤ 2 * ((yc b.1 0 + ε) - (yc a.1 0 + ε)) := by
      intro a b hab
      set w : Vec3 := (splitChart (yc b.1)).2 - (splitChart (yc a.1)).2
      by_cases hw : w = 0
      · rw [hw, norm_zero]
        have := hmono_t hab; linarith
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
      let u : Vec3 := ‖w‖⁻¹ • w
      have hun : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
      have hIcc : Icc a.1 b.1 ⊆ J := ordJ.out a.2 b.2
      let g : ℝ → ℝ := fun s => 2 * yc s 0 - @inner ℝ Vec3 _ u ((splitChart (yc s)).2)
      have hg_d (s : ℝ) (hs : s ∈ Icc a.1 b.1) :
          HasDerivAt g (2 * deriv (fun r => yc r 0) s - @inner ℝ Vec3 _ u (deriv (fun r => (splitChart (yc r)).2) s)) s :=
        ((hcb s (hIcc hs)).1.const_mul 2).sub (by convert (hasDerivAt_const s u).inner ℝ (hcb s (hIcc hs)).2.1 using 1; rw [inner_zero_left, add_zero])
      have hg_mono : MonotoneOn g (Icc a.1 b.1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a.1 b.1)
          (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg_d s (interior_subset hs)).deriv]
            have hcs := real_inner_le_norm u (deriv (fun r => (splitChart (yc r)).2) s)
            rw [hun, one_mul] at hcs
            linarith [(hcb s (hIcc (interior_subset hs))).2.2.2.1])
      have hle := hg_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have hinner_w : @inner ℝ Vec3 _ u w = ‖w‖ := by
        simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
        exact inv_mul_cancel_left₀ hwn.ne' ‖w‖
      have hsub : @inner ℝ Vec3 _ u ((splitChart (yc b.1)).2) - @inner ℝ Vec3 _ u ((splitChart (yc a.1)).2) = ‖w‖ := by
        rw [← inner_sub_right]; exact hinner_w
      change 2 * yc a.1 0 - @inner ℝ Vec3 _ u ((splitChart (yc a.1)).2) ≤ 2 * yc b.1 0 - @inner ℝ Vec3 _ u ((splitChart (yc b.1)).2) at hle
      linarith
    have : Nonempty J := hJne.to_subtype
    obtain ⟨tStar, ySp, _, htLim, hspLim⟩ := CausalDiamond.past_endpoint_of_nonnegative_time
      (fun s : J => yc s.1 0 + ε) (fun s : J => (splitChart (yc s.1)).2) hmono_t 2 (5 * ε + τ + 1) 0
      hspeed (fun s => by
        have hy := hyc_K s.1 s.2
        have h1 : ‖(splitChart (yc s.1)).2‖ ≤ ε + τ := by
          have hsq : ‖(splitChart (yc s.1)).2‖ ^ 2 ≤ (ε + τ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have : ∑ i : Fin 3, ‖(splitChart (yc s.1)).2 i‖ ^ 2 = ∑ i : Fin 3, (yc s.1 i.succ) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
            rw [this]; nlinarith [hy.1.1, hy.1.2, hy.2, hε, hτ, hτ_ε, hc]
          nlinarith [norm_nonneg ((splitChart (yc s.1)).2), hε, hτ, hsq]
        have h2 : |yc s.1 0 + ε| ≤ 2 * ε := abs_le.2 ⟨by linarith [hy.1.1, hε], by linarith [hy.1.2, hτ_ε, hε]⟩
        rw [sub_zero]; linarith)
      (fun s => by linarith [(hyc_K s.1 s.2).1.1])
    let yStar : Vec4 := splitChart.symm ((tStar - ε), ySp)
    have hyc_lim : Tendsto (fun s : J => yc s.1) atBot (𝓝 yStar) := by
      have h0 : Tendsto (fun s : J => yc s.1 0) atBot (𝓝 (tStar - ε)) := by
        simpa using htLim.sub_const ε
      exact (splitChart.symm.continuous.continuousAt.tendsto.comp (h0.prodMk_nhds hspLim)).congr
        fun s => by dsimp only [Function.comp_apply]; rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time (yc s.1)]; exact splitChart.symm_apply_apply (yc s.1)
    have hyStar_K : yStar ∈ K := hK_cpt.isClosed.mem_of_tendsto hyc_lim (Eventually.of_forall fun s => hyc_K s.1 s.2)
    obtain ⟨t₀, ht₀⟩ := hJne
    have hyStar_lt : yStar 0 < τ / 2 := by
      have hsm_t : StrictMonoOn (fun s => yc s 0) J :=
        strictMonoOn_of_deriv_pos ordJ.convex
          (fun s hs => (hcb s hs).1.continuousAt.continuousWithinAt)
          (fun s hs => (hcb s (interior_subset hs)).2.2.1)
      obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (oJ.mem_nhds ht₀)
      let t₁ : ℝ := t₀ - d / 2
      have ht₁ : t₁ ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [t₁, abs_of_pos (half_pos hd)]; linarith)
      have ht₁_lt : t₁ < t₀ := by dsimp [t₁]; linarith
      have hle : yStar 0 ≤ yc t₁ 0 :=
        le_of_tendsto ((EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt.tendsto.comp hyc_lim)
          (eventually_atBot.2 ⟨⟨t₁, ht₁⟩, fun s hs => hsm_t.monotoneOn s.2 ht₁ hs⟩)
      exact (hle.trans_lt (hsm_t ht₁ ht₀ ht₁_lt)).trans (hyc_Sφ t₀ ht₀).1.2
    have hφ_neg : φ yStar < 0 := by
      rcases lt_or_eq_of_le hyStar_K.2 with hlt | heq0
      · exact hlt
      · exfalso
        have hg_c (a b : Fin 4) : ContinuousOn (fun y => metricMatInChart G.toPseudoRiemannianMetric exp.symm y a b) U₀ :=
          fun y hy => ((AtlasChart.metricField_smooth G.toPseudoRiemannianMetric exp.symm hexp_atlas
            (exp.map_source (hU₀_sub hy))
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)).comp y
            (hsm.contMDiffAt (exp.open_source.mem_nhds (hU₀_sub hy)))).continuousAt.continuousWithinAt
        have hinv_c (a b : Fin 4) : ContinuousOn (fun y => (metricMatInChart G.toPseudoRiemannianMetric exp.symm y)⁻¹ a b) U₀ :=
          fun y hy => by
            let Mf (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := metricMatInChart G.toPseudoRiemannianMetric exp.symm z
            have hdet : (Mf y).det ≠ 0 :=
              metricMatInChart_det_ne_zero G.toPseudoRiemannianMetric exp.symm hexp_atlas (hU₀_sub hy : y ∈ exp.symm.target)
            have hmat_c : ContinuousWithinAt Mf U₀ y :=
              continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q => hg_c p q y hy
            have hdet_c : ContinuousWithinAt (fun z => (Mf z).det) U₀ y :=
              (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt hmat_c
            have hadj_c : ContinuousWithinAt (fun z => (Mf z).adjugate a b) U₀ y := by
              have hcont_adj : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.adjugate a b) := by
                have hA : ∀ (r c : Fin 4), Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A r c) := fun r c =>
                  (continuous_apply c).comp (continuous_apply r)
                simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
                refine continuous_finsetSum _ fun σ _ => (continuous_finsetProd _ fun r _ => ?_).const_smul (Equiv.Perm.sign σ)
                by_cases hr : σ r = b
                · have : (fun A : Matrix (Fin 4) (Fin 4) ℝ => Matrix.updateRow A b (Pi.single a (1 : ℝ)) (σ r) r) = fun _ => (Pi.single a (1 : ℝ) : Fin 4 → ℝ) r := by
                    funext A; rw [hr, Matrix.updateRow_self]
                  rw [this]; exact continuous_const
                · have : (fun A : Matrix (Fin 4) (Fin 4) ℝ => Matrix.updateRow A b (Pi.single a 1) (σ r) r) = fun A => A (σ r) r := by
                    funext A; rw [Matrix.updateRow_ne hr]
                  rw [this]; exact hA (σ r) r
              exact hcont_adj.continuousAt.comp_continuousWithinAt hmat_c
            have hformula : (fun z => (Mf z)⁻¹ a b) = fun z => (Mf z).det⁻¹ * (Mf z).adjugate a b := funext fun z => by
              rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
            rw [show (fun y => (metricMatInChart G.toPseudoRiemannianMetric exp.symm y)⁻¹ a b) = fun z => (Mf z).det⁻¹ * (Mf z).adjugate a b from hformula]
            exact (hdet_c.inv₀ hdet).mul hadj_c
        obtain ⟨δ, hδ, hpos_φ⟩ := hyperboloid_deriv_pos_nhd oU₀ (hK_U₀ hyStar_K)
          hg_c hinv_c
          (fun y hy => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2
            (metricMatInChart_det_ne_zero G.toPseudoRiemannianMetric exp.symm hexp_atlas (hU₀_sub hy : y ∈ exp.symm.target))))
          (fun y _ => metricMatInChart_symm _ _ y)
          (fun y _ => (metricMatInChart_symm _ _ y).inv)
          hclose hclose_inv (hgauss yStar hyStar_K) hc hτ_def (by linarith [hyStar_lt, hτ]) heq0
        obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 (hyc_lim.eventually (Metric.ball_mem_nhds yStar hδ))
        have hφ_mono : MonotoneOn (fun s => φ (yc s)) {s ∈ J | s ≤ s₀.1} := by
          intro a ha b hb hab
          have hsub : Icc a b ⊆ J := ordJ.out ha.1 hb.1
          have hφ_cd : ContDiff ℝ ∞ φ := by
            change ContDiff ℝ ∞ (fun y : Vec4 => (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c)
            fun_prop
          have hyc_d (s : ℝ) (hs : s ∈ J) : DifferentiableAt ℝ yc s :=
            ((contMDiffAt_of_mem_maximalAtlas hexp_atlas
              (by obtain ⟨y, hy, hyγ⟩ := hγ_U₀ s hs; rw [← hyγ]; exact exp.map_source (hU₀_sub hy))).comp s
              (htim.1.contMDiffAt (oJ.mem_nhds hs))).mdifferentiableAt (by simp) |>.differentiableAt
          have hφ_hd (s : ℝ) (hs : s ∈ J) :
              HasDerivAt (fun r => φ (yc r)) (∑ i : Fin 4, chartJet φ (yc s) i * (fderiv ℝ yc s 1) i) s := by
            have h1 := ((hφ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt.comp s (hyc_d s hs).hasFDerivAt).hasDerivAt
            refine h1.congr_deriv ?_
            change fderiv ℝ φ (yc s) (fderiv ℝ yc s 1) = _
            have hsum : fderiv ℝ yc s 1 = ∑ i : Fin 4, (fderiv ℝ yc s 1) i • EuclideanSpace.single i (1 : ℝ) :=
              WithLp.ofLp_injective 2 (funext fun k => by simp [EuclideanSpace.single, Pi.single_apply])
            conv_lhs => rw [hsum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, mul_comm]; rfl
          refine (monotoneOn_of_deriv_nonneg (f := fun s => φ (yc s)) (convex_Icc a b) ?_ ?_ ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
          · intro s hs; exact (hφ_hd s (hsub hs)).continuousAt.continuousWithinAt
          · intro s hs; exact (hφ_hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt
          · intro s hs
            have hsr : s ∈ J := hsub (interior_subset hs)
            rw [(hφ_hd s hsr).deriv]
            have hsB : yc s ∈ Metric.ball yStar δ := hs₀ ⟨s, hsr⟩ ((interior_subset hs).2.trans hb.2)
            exact (hpos_φ (yc s) ⟨hsB, hK_U₀ (hyc_K s hsr)⟩ (fderiv ℝ yc s 1) (hcb s hsr).2.2.2.2.1 (hcb s hsr).2.2.2.2.2.1).le
        have hle_φ : φ yStar ≤ φ (yc s₀.1) :=
          le_of_tendsto ((by fun_prop : Continuous φ).continuousAt.tendsto.comp hyc_lim)
            (eventually_atBot.2 ⟨s₀, fun s hs => hφ_mono ⟨s.2, hs⟩ ⟨s₀.2, le_rfl⟩ hs⟩)
        linarith [hle_φ, (hyc_Sφ s₀.1 s₀.2).2, heq0]
    have hx_in : exp yStar ∈ U ∪ W := by
      rcases eq_or_lt_of_le hyStar_K.1.1 with heq | hgt
      · left; exact hbot ⟨yStar, ⟨heq.symm, by simpa [heq] using hyStar_K.2⟩, rfl⟩
      · right; rw [hW_eq]; exact ⟨yStar, ⟨⟨hgt, hyStar_lt⟩, hφ_neg⟩, rfl⟩
    have hγ_lim : Tendsto (fun s : J => γ s.1) atBot (𝓝 (exp yStar)) :=
      ((hsm.continuousOn.continuousAt (exp.open_source.mem_nhds (hK_sub hyStar_K))).tendsto.comp hyc_lim).congr
        fun s => exp.right_inv (by obtain ⟨y, hy, hyγ⟩ := hγ_Sφ s.1 s.2; rw [← hyγ]; exact exp.map_source (hK_sub ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩))
    exact (hfree (exp yStar) hx_in).1 hγ_lim

omit [Nonempty S] in
/-- Given a common subdevelopment `C : CommonSubdev D₁ D₂` and a smooth orientation-preserving
Lorentzian local isometry `eψ` defined on an open neighborhood `exp₁ '' U₀` of the compact
hyperboloid cap `exp₁ '' K` (where `exp₁` is a framed Gauss-lemma chart in `D₁`) that agrees
with `C.map` on a bottom collar `{y ∈ Sφ | y 0 < -ε + δ'}`, glue `eψ |_{W₁}` onto `C.map`
to obtain a strictly larger `CommonSubdev D₁ D₂` containing `W₁ = exp₁ '' Sφ`. -/
theorem common_extension_of_hyperboloid_isometry
    {a : VacuumInitialData X S} {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    {exp₁ : OpenPartialHomeomorph Vec4 D₁.M}
    {eψ : OpenPartialHomeomorph D₁.M D₂.M}
    {U₀ : Set Vec4}
    {ε τ c R δ' : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hτ_def : τ ^ 2 = (121 / 100 : ℝ) * c)
    (hτ : 0 < τ) (hτ_ε : τ < ε / 2) (hR : ε + τ < R)
    (hδ' : 0 < δ') (_hδ'_lt : δ' < τ / 2 + ε)
    (oU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ exp₁.source)
    (hexp₁_atlas : exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hK_U₀ : {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆ U₀)
    (hclose₁ : ∀ y ∈ U₀, ∀ i j : Fin 4,
      |metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y i j - minkowskiMat i j| ≤ 1 / 64)
    (hclose₁_inv : ∀ y ∈ U₀, ∀ i j : Fin 4,
      |(metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64)
    (hfut₁ : ∀ y ∈ U₀, D₁.orient.FutureTimelikeAt (exp₁ y)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single 0 1)))
    (hgauss₁ : ∀ y ∈ {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0},
      ∀ w : Fin 4 → ℝ, Matrix.toBilin' (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y) (fun i => y i) w =
        Matrix.toBilin' minkowskiMat (fun i => y i) w)
    (hiso_ψ : D₁.metric.IsLocalIsometry D₂.metric eψ)
    (hori_ψ : D₁.orient.Preserves D₂.orient eψ)
    (hψ_src : exp₁ '' U₀ ⊆ eψ.source)
    (hbot₁ : exp₁ '' {y : Vec4 | y 0 = -ε ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (-ε - τ) ^ 2 + c ≤ 0} ⊆ C.map.source)
    (hfut_K₁ : exp₁ '' {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆
      D₁.orient.chronologicalFuture (range D₁.marking.map))
    (hfut_K₂ : (eψ ∘ exp₁) '' {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆
      D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hagree_collar : ∀ y ∈ {y : Vec4 | y 0 ∈ Ioo (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c < 0},
      y 0 < -ε + δ' → exp₁ y ∈ C.map.source ∧ eψ (exp₁ y) = C.map (exp₁ y))
    (hbot_eq : ∀ y ∈ {y : Vec4 | y 0 = -ε ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (-ε - τ) ^ 2 + c ≤ 0},
      eψ (exp₁ y) = C.map (exp₁ y)) :
    ∃ C' : CommonSubdev D₁ D₂,
      C'.map.source = C.map.source ∪ exp₁ '' {y : Vec4 | y 0 ∈ Ioo (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c < 0} ∧
      ∀ p ∈ C.map.source, C'.map p = C.map p := by
  classical
  let φ (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c
  let K : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ φ y ≤ 0}
  let Sφ : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε) (τ / 2) ∧ φ y < 0}
  let W₁ : Set D₁.M := exp₁ '' Sφ
  let W₂ : Set D₂.M := eψ '' W₁
  let exp₂ : OpenPartialHomeomorph Vec4 D₂.M := exp₁.trans eψ
  have hSφ_open : IsOpen Sφ :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (isOpen_Iio.preimage (((continuous_finsetSum _ fun i _ =>
        ((EuclideanSpace.proj i.succ).continuous.pow 2)).sub
        (((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).pow 2)).add continuous_const))
  have hSφ_K : Sφ ⊆ K := fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩
  have hU₀_exp₂ : U₀ ⊆ exp₂.source := fun y hy => ⟨hU₀_sub hy, hψ_src ⟨y, hy, rfl⟩⟩
  have hW₁_open : IsOpen W₁ :=
    exp₁.isOpen_image_of_subset_source hSφ_open (hSφ_K.trans (hK_U₀.trans hU₀_sub))
  have hW₂_open : IsOpen W₂ :=
    eψ.isOpen_image_of_subset_source hW₁_open (fun p ⟨y, hy, hyp⟩ => hyp ▸ hψ_src ⟨y, hK_U₀ (hSφ_K hy), rfl⟩)
  have hW₁_sub : W₁ ⊆ eψ.source := fun p ⟨y, hy, hyp⟩ => hyp ▸ hψ_src ⟨y, hK_U₀ (hSφ_K hy), rfl⟩
  have hexp₂_atlas : exp₂.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp₂.symm
      (fun q hq => ((contMDiffAt_of_mem_maximalAtlas hexp₁_atlas hq.2).comp q
        (hiso_ψ.2.1.contMDiffAt (eψ.open_target.mem_nhds hq.1))).contMDiffWithinAt)
      (fun y hy => ((hiso_ψ.1.contMDiffAt (eψ.open_source.mem_nhds hy.2)).comp y
        (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds hy.1))).contMDiffWithinAt)
  have hsm₂ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₂ : Vec4 → D₂.M) exp₂.source :=
    fun y hy => ((hiso_ψ.1.contMDiffAt (eψ.open_source.mem_nhds hy.2)).comp y
      (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds hy.1))).contMDiffWithinAt
  -- The metric matrix in `exp₂` equals the metric matrix in `exp₁` identically on `U₀`.
  have hmat_eq (y : Vec4) (hy : y ∈ U₀) :
      metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y =
        metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y := by
    ext i j
    have hy1 : y ∈ exp₁.source := hU₀_sub hy
    have hy2 : y ∈ exp₂.source := hU₀_exp₂ hy
    have h1 := metricMatInChart_quad D₂.metric exp₂ hexp₂_atlas hy2
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single j 1))
    have h2 := metricMatInChart_quad D₁.metric exp₁ hexp₁_atlas hy1
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single j 1))
    have hinv_id {N : Type uM} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold 𝓘(ℝ, Vec4) ∞ N]
        (e : OpenPartialHomeomorph Vec4 N) (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ N)
        (hse : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (e : Vec4 → _) e.source) (hy' : y ∈ e.source) (k : Fin 4) :
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e.symm : _ → Vec4) (e y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e : Vec4 → _) y (EuclideanSpace.single k 1)) =
        EuclideanSpace.single k 1 := by
      have hev : (e.symm : _ → Vec4) ∘ (e : Vec4 → _) =ᶠ[𝓝 y] _root_.id :=
        Filter.mem_of_superset (e.open_source.mem_nhds hy') fun z hz => e.left_inv hz
      have hc := mfderiv_comp_apply y
        ((contMDiffAt_of_mem_maximalAtlas he (e.map_source hy')).mdifferentiableAt (by simp))
        ((hse.contMDiffAt (e.open_source.mem_nhds hy')).mdifferentiableAt (by simp)) (EuclideanSpace.single k 1)
      rw [← hc, hev.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)), mfderiv_id]; rfl
    have h1' : D₂.metric.form (exp₂ y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single j 1)) =
        metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y i j := by
      rw [h1, hinv_id exp₂ hexp₂_atlas hsm₂ hy2 i, hinv_id exp₂ hexp₂_atlas hsm₂ hy2 j]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro b _ hb; simp [EuclideanSpace.single, hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha; simp [EuclideanSpace.single, ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2' : D₁.metric.form (exp₁ y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single j 1)) =
        metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y i j := by
      rw [h2, hinv_id exp₁ hexp₁_atlas hsm₁ hy1 i, hinv_id exp₁ hexp₁_atlas hsm₁ hy1 j]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro b _ hb; simp [EuclideanSpace.single, hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha; simp [EuclideanSpace.single, ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hpush (k : Fin 4) :
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single k 1) =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ : D₁.M → D₂.M) (exp₁ y)
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single k 1)) :=
      mfderiv_comp_apply y
        (hiso_ψ.1.contMDiffAt (eψ.open_source.mem_nhds (hψ_src ⟨y, hy, rfl⟩)) |>.mdifferentiableAt (by simp))
        (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds hy1) |>.mdifferentiableAt (by simp)) (EuclideanSpace.single k 1)
    rw [← h1', ← h2', hpush i, hpush j]
    exact hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩) _ _
  have hfut₂ (y : Vec4) (hy : y ∈ U₀) :
      D₂.orient.FutureTimelikeAt (exp₂ y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single 0 1)) := by
    have hpush := mfderiv_comp_apply y
      (hiso_ψ.1.contMDiffAt (eψ.open_source.mem_nhds (hψ_src ⟨y, hy, rfl⟩)) |>.mdifferentiableAt (by simp))
      (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds (hU₀_sub hy)) |>.mdifferentiableAt (by simp)) (EuclideanSpace.single 0 1)
    change D₂.orient.FutureTimelikeAt (eψ (exp₁ y)) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((eψ : D₁.M → D₂.M) ∘ exp₁) y (EuclideanSpace.single 0 1))
    rw [hpush]
    have h1 := hfut₁ y hy
    exact ⟨(hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩) _ _).trans_lt h1.1,
      by
        have hpos := hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩)
          (D₁.orient.field (exp₁ y)) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single 0 1))
        have hft_o : D₂.orient.FutureTimelikeAt (eψ (exp₁ y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ : D₁.M → D₂.M) (exp₁ y) (D₁.orient.field (exp₁ y))) :=
          ⟨(hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩) _ _).trans_lt (D₁.orient.timelike _),
            by change D₂.metric.form (eψ (exp₁ y)) (D₂.orient.field (eψ (exp₁ y))) _ < 0; exact hori_ψ (exp₁ y) (hψ_src ⟨y, hy, rfl⟩)⟩
        have hnz : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ : D₁.M → D₂.M) (exp₁ y)
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single 0 1)) ≠ 0 :=
          fun hz => by
            have := hpos.trans_lt h1.2
            have hz' := (hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩) _ _).trans_lt h1.1
            simp [hz] at hz'
        exact D₂.metric.pair_neg_of_future
          hft_o.1 (D₂.orient.timelike _) (by rw [D₂.metric.symmetric]; exact hft_o.2)
          ⟨((hiso_ψ.2.2 (exp₁ y) (hψ_src ⟨y, hy, rfl⟩) _ _).trans_lt h1.1).le, (hpos.trans_lt h1.2).le⟩ hnz⟩
  -- Helper: agreement on overlap via vertical segment to the bottom collar.
  have hagree_pair (D_a : GHDevelopment.{uM, uX, uS, 0} a Vec4) (D_b : GHDevelopment.{uM, uX, uS, 0} a Vec4)
      (Cab : CommonSubdev D_a D_b) (expa : OpenPartialHomeomorph Vec4 D_a.M)
      (f_ab : OpenPartialHomeomorph D_a.M D_b.M)
      (ha_sub : U₀ ⊆ expa.source)
      (hsma : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (expa : Vec4 → D_a.M) expa.source)
      (hf_iso : D_a.metric.IsLocalIsometry D_b.metric f_ab)
      (hfa_src : expa '' U₀ ⊆ f_ab.source)
      (hfut_a : ∀ y ∈ U₀, D_a.orient.FutureTimelikeAt (expa y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (expa : Vec4 → D_a.M) y (EuclideanSpace.single 0 1)))
      (hfut_Ka : expa '' K ⊆ D_a.orient.chronologicalFuture (range D_a.marking.map))
      (hcol_ab : ∀ y ∈ Sφ, y 0 < -ε + δ' → expa y ∈ Cab.map.source ∧ f_ab (expa y) = Cab.map (expa y))
      {p : D_a.M} (hpC : p ∈ Cab.map.source) (hpW : p ∈ expa '' Sφ) :
      f_ab p = Cab.map p := by
    obtain ⟨y, hyS, rfl⟩ := hpW
    let s₀ : ℝ := (-ε + min (y 0) (-ε + δ')) / 2
    have hs₀_gt : -ε < s₀ := by dsimp [s₀]; have := lt_min hyS.1.1 (by linarith : -ε < -ε + δ'); linarith
    have hs₀_lt_y : s₀ < y 0 := by dsimp [s₀]; linarith [hyS.1.1, min_le_left (y 0) (-ε + δ')]
    have hs₀_lt_col : s₀ < -ε + δ' := by dsimp [s₀]; linarith [min_le_right (y 0) (-ε + δ'), hyS.1.1]
    let σ : ℝ → D_a.M := fun t => expa (splitChart.symm (t, (splitChart y).2))
    have hseg_Sφ : ∀ t ∈ Icc s₀ (y 0), splitChart.symm (t, (splitChart y).2) ∈ Sφ := fun t ht => by
      have ht_lo : -ε < t := lt_of_lt_of_le hs₀_gt ht.1
      have ht_hi : t < τ / 2 := lt_of_le_of_lt ht.2 hyS.1.2
      have hφ_le : φ (splitChart.symm (t, (splitChart y).2)) ≤ φ y := by
        have h1 : ∑ i : Fin 3, (splitChart.symm (t, (splitChart y).2) i.succ) ^ 2 = ∑ i : Fin 3, (y i.succ) ^ 2 := rfl
        have h2 : (splitChart.symm (t, (splitChart y).2) 0 - τ) ^ 2 ≥ (y 0 - τ) ^ 2 := by
          rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time, splitChart.apply_symm_apply]; nlinarith [ht.2, hyS.1.2, hτ]
        change (∑ i : Fin 3, (splitChart.symm (t, (splitChart y).2) i.succ) ^ 2) - (splitChart.symm (t, (splitChart y).2) 0 - τ) ^ 2 + c ≤ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c
        linarith [h1, h2]
      exact ⟨⟨ht_lo, ht_hi⟩, lt_of_le_of_lt hφ_le hyS.2⟩
    have hseg_open : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t ∈ Ioo (s₀ - δ₁) (y 0 + δ₁), splitChart.symm (t, (splitChart y).2) ∈ Sφ := by
      have hcont : Continuous (fun t : ℝ => splitChart.symm (t, (splitChart y).2)) :=
        splitChart.symm.continuous.comp (continuous_id.prodMk continuous_const)
      have ho : IsOpen ((fun t : ℝ => splitChart.symm (t, (splitChart y).2)) ⁻¹' Sφ) := hSφ_open.preimage hcont
      obtain ⟨d1, hd1, hb1⟩ := Metric.mem_nhds_iff.1 (ho.mem_nhds (hseg_Sφ s₀ ⟨le_rfl, hs₀_lt_y.le⟩))
      obtain ⟨d2, hd2, hb2⟩ := Metric.mem_nhds_iff.1 (ho.mem_nhds (hseg_Sφ (y 0) ⟨hs₀_lt_y.le, le_rfl⟩))
      refine ⟨min d1 d2, lt_min hd1 hd2, fun t ht => ?_⟩
      by_cases h1 : t < s₀
      · exact hb1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, min_le_left d1 d2])
      · by_cases h2 : y 0 < t
        · exact hb2 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2, min_le_right d1 d2])
        · exact hseg_Sφ t ⟨not_lt.1 h1, not_lt.1 h2⟩
    obtain ⟨δ₁, hδ₁, hJ_Sφ⟩ := hseg_open
    let J : Set ℝ := Ioo (s₀ - δ₁) (y 0 + δ₁)
    have oJ : IsOpen J := isOpen_Ioo
    have hIcc_J : Icc s₀ (y 0) ⊆ J := fun t ht => ⟨by linarith [ht.1, hδ₁], by linarith [ht.2, hδ₁]⟩
    have hσ_sub : ∀ t ∈ J, σ t ∈ expa '' U₀ := fun t ht => ⟨_, hK_U₀ (hSφ_K (hJ_Sφ t ht)), rfl⟩
    have hσ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ σ J := fun t ht => by
      have hp_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ (fun r : ℝ => splitChart.symm (r, (splitChart y).2)) t :=
        (splitChart.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact ((hsma.contMDiffAt (expa.open_source.mem_nhds (ha_sub (hK_U₀ (hSφ_K (hJ_Sφ t ht)))))).comp t hp_sm).contMDiffWithinAt
    have hσ_ft : ∀ t ∈ J, D_a.orient.FutureTimelikeAt (σ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ t) := fun t ht => by
      have hp_d : HasDerivAt (fun r : ℝ => splitChart.symm (r, (splitChart y).2)) (EuclideanSpace.single 0 (1 : ℝ)) t := by
        have hlin : (fun r : ℝ => splitChart.symm (r, (splitChart y).2)) = fun r => r • EuclideanSpace.single 0 (1 : ℝ) + splitChart.symm (0, (splitChart y).2) := by
          funext r; apply splitChart.injective; rw [splitChart.apply_symm_apply, map_add, map_smul, splitChart.apply_symm_apply]
          exact Prod.ext (by simp [EuclideanSpace.single]) (by ext i; simp [EuclideanSpace.single])
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add_const (splitChart.symm (0, (splitChart y).2))
      have hde := (hsma.contMDiffAt (expa.open_source.mem_nhds (ha_sub (hK_U₀ (hSφ_K (hJ_Sφ t ht)))))).mdifferentiableAt (by simp)
      have hvel : curveVelocity (I := 𝓘(ℝ, Vec4)) σ t =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (expa : Vec4 → D_a.M) (splitChart.symm (t, (splitChart y).2)) (EuclideanSpace.single 0 1) := by
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((expa : Vec4 → D_a.M) ∘ fun r => splitChart.symm (r, (splitChart y).2)) t (1 : ℝ) = _
        rw [mfderiv_comp_apply t hde hp_d.differentiableAt.mdifferentiableAt (1 : ℝ)]
        have hp_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun r => splitChart.symm (r, (splitChart y).2)) t (1 : ℝ) = EuclideanSpace.single 0 1 := by
          rw [mfderiv_eq_fderiv]; exact congrArg (fun L : ℝ →L[ℝ] Vec4 => L 1) hp_d.hasFDerivAt.fderiv |>.trans (by simp)
        rw [hp_mf]
      rw [hvel]; exact hfut_a _ (hK_U₀ (hSφ_K (hJ_Sφ t ht)))
    have hIcc_C : σ '' Icc s₀ (y 0) ⊆ Cab.map.source := by
      rintro _ ⟨t, ht, rfl⟩
      have hσ_fut : σ t ∈ D_a.orient.causalFuture (range D_a.marking.map) :=
        let ⟨s, hs, hst⟩ := hfut_Ka ⟨_, hSφ_K (hseg_Sφ t ht), rfl⟩; ⟨s, hs, hst.causal⟩
      have hσ_past : D_a.orient.Causal (σ t) (expa y) := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [show σ (y 0) = expa y by dsimp only [σ]; rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y, splitChart.symm_apply_apply]]; exact Relation.ReflTransGen.refl
        · have hc := (chron_of_futureTimelikeOn oJ ordConnected_Ioo ⟨hσ_sm, hσ_ft⟩ (hIcc_J ht) (hIcc_J ⟨hs₀_lt_y.le, le_rfl⟩) hlt).causal
          have hσy : σ (y 0) = expa y := by dsimp only [σ]; rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y, splitChart.symm_apply_apply]
          rwa [hσy] at hc
      have : SecondCountableTopology D_a.M := D_a.secondCountable
      have : LocallyCompactSpace D_a.M := ChartedSpace.locallyCompactSpace Vec4 D_a.M
      have : SigmaCompactSpace D_a.M := inferInstance
      exact causalPast_inter_cauchyFuture_subset D_a.stronglyCausal D_a.compactDiamonds
        D_a.achronal D_a.cauchy Cab.map.open_source Cab.cauchy_source hpC hσ_fut hσ_past
    have hU_sub_y : ∀ t ∈ Icc s₀ (y 0), splitChart.symm (t, (splitChart y).2) ∈ Sφ ∩ (expa ⁻¹' Cab.map.source) :=
      fun t ht => ⟨hseg_Sφ t ht, hIcc_C ⟨t, ht, rfl⟩⟩
    have ho_y : IsOpen (Sφ ∩ (expa ⁻¹' Cab.map.source)) :=
      isOpen_iff_mem_nhds.2 fun z ⟨hzS, hzC⟩ =>
        Filter.inter_mem (hSφ_open.mem_nhds hzS)
          ((hsma.continuousOn.continuousAt (expa.open_source.mem_nhds (ha_sub (hK_U₀ (hSφ_K hzS))))).preimage_mem_nhds
            (Cab.map.open_source.mem_nhds hzC))
    have htube_pre : ∃ (a1 b1 r1 : ℝ), a1 < s₀ ∧ y 0 < b1 ∧ 0 < r1 ∧
        ∀ z : Vec4, z 0 ∈ Ioo a1 b1 → (splitChart z).2 ∈ Metric.ball ((splitChart y).2) r1 →
          z ∈ Sφ ∩ (expa ⁻¹' Cab.map.source) := by
      have hopen_p : IsOpen ((fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) ⁻¹' (Sφ ∩ (expa ⁻¹' Cab.map.source))) :=
        ho_y.preimage splitChart.symm.continuous
      have hsub_p : Icc s₀ (y 0) ×ˢ ({(splitChart y).2} : Set Vec3) ⊆
          (fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) ⁻¹' (Sφ ∩ (expa ⁻¹' Cab.map.source)) := by
        rintro ⟨t, x⟩ ⟨ht, hx⟩; simp only [mem_singleton_iff] at hx; subst hx; exact hU_sub_y t ht
      obtain ⟨U1, V1, oU1, oV1, hIcc_U1, hsp_V1, hprod⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hopen_p hsub_p
      obtain ⟨da, hda, hba⟩ := Metric.mem_nhds_iff.1 (oU1.mem_nhds (hIcc_U1 ⟨le_rfl, hs₀_lt_y.le⟩))
      obtain ⟨db, hdb, hbb⟩ := Metric.mem_nhds_iff.1 (oU1.mem_nhds (hIcc_U1 ⟨hs₀_lt_y.le, le_rfl⟩))
      obtain ⟨r1, hr1, hbr⟩ := Metric.mem_nhds_iff.1 (oV1.mem_nhds (hsp_V1 (mem_singleton _)))
      refine ⟨s₀ - min da db, y 0 + min da db, r1, by linarith [lt_min hda hdb], by linarith [lt_min hda hdb], hr1,
        fun z hz0 hzx => ?_⟩
      have hmemU1 : z 0 ∈ U1 := by
        by_cases h1 : z 0 < s₀
        · exact hba (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz0.1, min_le_left da db])
        · by_cases h2 : y 0 < z 0
          · exact hbb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz0.2, min_le_right da db])
          · exact hIcc_U1 ⟨not_lt.1 h1, not_lt.1 h2⟩
      have hres := hprod (Set.mk_mem_prod hmemU1 (hbr hzx))
      change splitChart.symm ((z 0), (splitChart z).2) ∈ Sφ ∩ (expa ⁻¹' Cab.map.source) at hres
      have hz : splitChart.symm (z 0, (splitChart z).2) = z := by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time z]; exact splitChart.symm_apply_apply z
      rwa [hz] at hres
    obtain ⟨a1, b1, r1, ha1, hb1, hr1, hcyl_sub⟩ := htube_pre
    let Cyl : Set Vec4 := {z : Vec4 | z 0 ∈ Ioo a1 b1 ∧ (splitChart z).2 ∈ Metric.ball ((splitChart y).2) r1}
    have hCyl_open : IsOpen Cyl :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
        (Metric.isOpen_ball.preimage (by
          change Continuous (fun z : Vec4 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => z i.succ))
          exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp
            (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous)))
    have hCyl_conv : Convex ℝ Cyl := fun z1 hz1 z2 hz2 α β hα hβ hαβ =>
      ⟨convex_Ioo a1 b1 hz1.1 hz2.1 hα hβ hαβ, by
        have hsp : (splitChart (α • z1 + β • z2)).2 = α • (splitChart z1).2 + β • (splitChart z2).2 := by
          ext i; simp [Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space]
        rw [hsp]; exact (convex_ball ((splitChart y).2) r1) hz1.2 hz2.2 hα hβ hαβ⟩
    let U_seg : Set D_a.M := expa '' Cyl
    have hU_seg_open : IsOpen U_seg :=
      expa.isOpen_image_of_subset_source hCyl_open (fun z hz => ha_sub (hK_U₀ (hSφ_K (hcyl_sub z hz.1 hz.2).1)))
    have hU_seg_conn : IsPreconnected U_seg :=
      hCyl_conv.isPreconnected.image expa (hsma.continuousOn.mono fun z hz => ha_sub (hK_U₀ (hSφ_K (hcyl_sub z hz.1 hz.2).1)))
    have hU_seg_sub_f : U_seg ⊆ f_ab.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ hfa_src ⟨z, hK_U₀ (hSφ_K (hcyl_sub z hz.1 hz.2).1), rfl⟩
    have hU_seg_sub_C : U_seg ⊆ Cab.map.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ (hcyl_sub z hz.1 hz.2).2
    have hev_eq : (f_ab : D_a.M → D_b.M) =ᶠ[𝓝 (σ s₀)] (Cab.map : D_a.M → D_b.M) := by
      have hU_col : IsOpen (expa '' {z ∈ Sφ | z 0 < -ε + δ'}) :=
        expa.isOpen_image_of_subset_source (hSφ_open.inter (isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous))
          (fun z hz => ha_sub (hK_U₀ (hSφ_K hz.1)))
      filter_upwards [hU_col.mem_nhds ⟨_, ⟨hseg_Sφ s₀ ⟨le_rfl, hs₀_lt_y.le⟩, hs₀_lt_col⟩, rfl⟩] with q hq
      obtain ⟨z, ⟨hzS, hz_lt⟩, rfl⟩ := hq
      exact (hcol_ab z hzS hz_lt).2
    have hval0 : f_ab (σ s₀) = Cab.map (σ s₀) := hev_eq.self_of_nhds
    have hdiff0 : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) f_ab (σ s₀) = hval0 ▸ mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Cab.map (σ s₀) := by
      have hmf := hev_eq.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4))
      have haux : ∀ {q₁ q₂ : D_b.M} (hq : q₁ = q₂)
          (L₁ : TangentSpace 𝓘(ℝ, Vec4) (σ s₀) →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) q₁)
          (L₂ : TangentSpace 𝓘(ℝ, Vec4) (σ s₀) →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) q₂),
          L₁ = (tangentSpaceCast 𝓘(ℝ, Vec4) q₂ q₁ : TangentSpace 𝓘(ℝ, Vec4) q₂ →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) q₁).comp L₂ →
            L₁ = hq ▸ L₂ := by
        rintro _ _ rfl _ _ h; exact h.trans (ContinuousLinearMap.ext fun _ => rfl)
      exact haux hval0 _ _ hmf
    have hs₀_U : σ s₀ ∈ U_seg := ⟨splitChart.symm (s₀, (splitChart y).2), ⟨⟨ha1, hs₀_lt_y.trans hb1⟩, Metric.mem_ball_self hr1⟩, rfl⟩
    have hy_U : expa y ∈ U_seg := ⟨y, ⟨⟨hs₀_lt_y.trans' ha1, hb1⟩, Metric.mem_ball_self hr1⟩, rfl⟩
    exact localIsometry_agrees_on_preconnected hf_iso Cab.isometry hU_seg_open hU_seg_conn
      hU_seg_sub_f hU_seg_sub_C hs₀_U hval0 hdiff0 hy_U
  have hbot₂ : exp₂ '' {y : Vec4 | y 0 = -ε ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (-ε - τ) ^ 2 + c ≤ 0} ⊆ C.map.target := by
    rintro _ ⟨y, hy, rfl⟩
    change eψ (exp₁ y) ∈ C.map.target
    rw [hbot_eq y hy]
    exact C.map.map_source (hbot₁ ⟨y, hy, rfl⟩)
  have hcol_ba : ∀ y ∈ Sφ, y 0 < -ε + δ' → exp₂ y ∈ C.map.symm.source ∧ eψ.symm (exp₂ y) = C.map.symm (exp₂ y) := by
    intro y hy hlt
    obtain ⟨hsrc, heq⟩ := hagree_collar y hy hlt
    have heq' : eψ (exp₁ y) = C.map (exp₁ y) := heq
    have htgt : exp₂ y ∈ C.map.target := by change eψ (exp₁ y) ∈ C.map.target; rw [heq']; exact C.map.map_source hsrc
    refine ⟨htgt, ?_⟩
    change eψ.symm (eψ (exp₁ y)) = C.map.symm (eψ (exp₁ y))
    rw [eψ.left_inv (hψ_src ⟨y, hK_U₀ (hSφ_K hy), rfl⟩), heq', C.map.left_inv hsrc]
  have hagree_12 : ∀ p ∈ C.map.source ∩ W₁, eψ p = C.map p := fun p ⟨hpC, hpW⟩ =>
    hagree_pair D₁ D₂ C exp₁ eψ hU₀_sub hsm₁ hiso_ψ hψ_src hfut₁ hfut_K₁ hagree_collar hpC hpW
  have hagree_21 : ∀ q ∈ C.map.target ∩ W₂, eψ.symm q = C.map.symm q := fun q ⟨hqC, hqW⟩ =>
    hagree_pair D₂ D₁ C.symm exp₂ eψ.symm hU₀_exp₂ hsm₂ hiso_ψ.inverse
      (fun p ⟨y, hy, hyp⟩ => hyp ▸ eψ.map_source (hψ_src ⟨y, hy, rfl⟩)) hfut₂ hfut_K₂ hcol_ba hqC
      (let ⟨p, ⟨y, hy, hyp⟩, hpq⟩ := hqW; ⟨y, hy, by change eψ (exp₁ y) = q; rwa [hyp]⟩)
  let fwd : D₁.M → D₂.M := fun p => if p ∈ C.map.source then C.map p else eψ p
  let inv : D₂.M → D₁.M := fun q => if q ∈ C.map.target then C.map.symm q else eψ.symm q
  let gmap : OpenPartialHomeomorph D₁.M D₂.M :=
    { toFun := fwd
      invFun := inv
      source := C.map.source ∪ W₁
      target := C.map.target ∪ W₂
      map_source' := fun p hp => by
        by_cases hC : p ∈ C.map.source
        · left; dsimp [fwd]; rw [ite_eq_left hC]; exact C.map.map_source hC
        · right; dsimp [fwd]; rw [ite_eq_right hC]; exact ⟨p, hp.resolve_left hC, rfl⟩
      map_target' := fun q hq => by
        by_cases hC : q ∈ C.map.target
        · left; dsimp [inv]; rw [ite_eq_left hC]; exact C.map.map_target hC
        · right; dsimp [inv]; rw [ite_eq_right hC]
          obtain ⟨p, hpW, rfl⟩ := hq.resolve_left hC
          rwa [eψ.left_inv (hW₁_sub hpW)]
      left_inv' := fun p hp => by
        by_cases hC : p ∈ C.map.source
        · dsimp [fwd, inv]; rw [ite_eq_left hC, ite_eq_left (C.map.map_source hC), C.map.left_inv hC]
        · have hpW : p ∈ W₁ := hp.resolve_left hC
          dsimp [fwd, inv]; rw [ite_eq_right hC]
          by_cases hCt : eψ p ∈ C.map.target
          · rw [ite_eq_left hCt, ← hagree_21 (eψ p) ⟨hCt, ⟨p, hpW, rfl⟩⟩, eψ.left_inv (hW₁_sub hpW)]
          · rw [ite_eq_right hCt, eψ.left_inv (hW₁_sub hpW)]
      right_inv' := fun q hq => by
        by_cases hC : q ∈ C.map.target
        · dsimp [fwd, inv]; rw [ite_eq_left hC, ite_eq_left (C.map.map_target hC), C.map.right_inv hC]
        · have hqW : q ∈ W₂ := hq.resolve_left hC
          obtain ⟨p, hpW, rfl⟩ := hqW
          dsimp [fwd, inv]; rw [ite_eq_right hC, eψ.left_inv (hW₁_sub hpW)]
          by_cases hCs : p ∈ C.map.source
          · rw [ite_eq_left hCs, ← hagree_12 p ⟨hCs, hpW⟩]
          · rw [ite_eq_right hCs]
      open_source := C.map.open_source.union hW₁_open
      open_target := C.map.open_target.union hW₂_open
      continuousOn_toFun := by
        intro p hp
        rcases hp with hC | hW
        · exact ((C.isometry.1.continuousOn.continuousAt (C.map.open_source.mem_nhds hC)).congr
            (Filter.mem_of_superset (C.map.open_source.mem_nhds hC) fun z hz => (ite_eq_left hz).symm)).continuousWithinAt
        · exact ((hiso_ψ.1.continuousOn.continuousAt (eψ.open_source.mem_nhds (hW₁_sub hW))).congr
            (Filter.mem_of_superset (hW₁_open.mem_nhds hW) fun z hz => by
              dsimp [fwd]; by_cases hC : z ∈ C.map.source
              · rw [ite_eq_left hC]; exact hagree_12 z ⟨hC, hz⟩
              · rw [ite_eq_right hC])).continuousWithinAt
      continuousOn_invFun := by
        intro q hq
        rcases hq with hC | hW
        · exact ((C.isometry.2.1.continuousOn.continuousAt (C.map.open_target.mem_nhds hC)).congr
            (Filter.mem_of_superset (C.map.open_target.mem_nhds hC) fun z hz => (ite_eq_left hz).symm)).continuousWithinAt
        · have hq_e : q ∈ eψ.target := let ⟨p, hpW, hpq⟩ := hW; hpq ▸ eψ.map_source (hW₁_sub hpW)
          exact ((hiso_ψ.2.1.continuousOn.continuousAt (eψ.open_target.mem_nhds hq_e)).congr
            (Filter.mem_of_superset (hW₂_open.mem_nhds hW) fun z hz => by
              dsimp [inv]; by_cases hC : z ∈ C.map.target
              · rw [ite_eq_left hC]; exact hagree_21 z ⟨hC, hz⟩
              · rw [ite_eq_right hC])).continuousWithinAt }
  have : SecondCountableTopology D₁.M := D₁.secondCountable
  have : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace Vec4 D₁.M
  have : SigmaCompactSpace D₁.M := inferInstance
  have : SecondCountableTopology D₂.M := D₂.secondCountable
  have : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace Vec4 D₂.M
  have : SigmaCompactSpace D₂.M := inferInstance
  have hC1 : D₁.orient.IsCauchyOn (range D₁.marking.map) gmap.source :=
    isCauchyOn_union_hyperboloid_cap D₁.stronglyCausal D₁.compactDiamonds D₁.achronal D₁.cauchy
      C.map.open_source C.cauchy_source hW₁_open hε hτ hτ_ε hc hτ_def hR hexp₁_atlas hsm₁
      (hK_U₀.trans hU₀_sub) ⟨U₀, oU₀, hU₀_sub, hK_U₀, hclose₁, hclose₁_inv, hfut₁⟩ rfl hbot₁ hgauss₁
  have hC2 : D₂.orient.IsCauchyOn (range D₂.marking.map) gmap.target :=
    isCauchyOn_union_hyperboloid_cap D₂.stronglyCausal D₂.compactDiamonds D₂.achronal D₂.cauchy
      C.map.open_target C.cauchy_target hW₂_open hε hτ hτ_ε hc hτ_def hR hexp₂_atlas hsm₂
      (hK_U₀.trans hU₀_exp₂) ⟨U₀, oU₀, hU₀_exp₂, hK_U₀,
        fun y hy i j => by rw [hmat_eq y hy]; exact hclose₁ y hy i j,
        fun y hy i j => by rw [hmat_eq y hy]; exact hclose₁_inv y hy i j,
        hfut₂⟩ (by change eψ '' (exp₁ '' Sφ) = exp₂ '' Sφ; ext q; simp [exp₂]) hbot₂
      (fun y hy w => by rw [hmat_eq y (hK_U₀ hy)]; exact hgauss₁ y hy w)
  have hev_C (p : D₁.M) (hp : p ∈ C.map.source) : (gmap : D₁.M → D₂.M) =ᶠ[𝓝 p] C.map :=
    Filter.mem_of_superset (C.map.open_source.mem_nhds hp) fun z hz => ite_eq_left hz
  have hev_W (p : D₁.M) (hp : p ∈ W₁) : (gmap : D₁.M → D₂.M) =ᶠ[𝓝 p] eψ :=
    Filter.mem_of_superset (hW₁_open.mem_nhds hp) fun z hz => by
      change fwd z = eψ z
      dsimp only [fwd]; by_cases hC : z ∈ C.map.source
      · rw [ite_eq_left hC]; exact (hagree_12 z ⟨hC, hz⟩).symm
      · rw [ite_eq_right hC]
  refine ⟨{
    map := gmap
    isometry := ⟨
      fun p hp => by
        rcases hp with hC | hW
        · exact ((C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hC)).congr_of_eventuallyEq (hev_C p hC)).contMDiffWithinAt
        · exact ((hiso_ψ.1.contMDiffAt (eψ.open_source.mem_nhds (hW₁_sub hW))).congr_of_eventuallyEq (hev_W p hW)).contMDiffWithinAt,
      fun q hq => by
        rcases hq with hC | hW
        · exact ((C.isometry.2.1.contMDiffAt (C.map.open_target.mem_nhds hC)).congr_of_eventuallyEq
            (Filter.mem_of_superset (C.map.open_target.mem_nhds hC) fun z hz => ite_eq_left hz)).contMDiffWithinAt
        · have hq_e : q ∈ eψ.target := let ⟨p, hpW, hpq⟩ := hW; hpq ▸ eψ.map_source (hW₁_sub hpW)
          exact ((hiso_ψ.2.1.contMDiffAt (eψ.open_target.mem_nhds hq_e)).congr_of_eventuallyEq
            (Filter.mem_of_superset (hW₂_open.mem_nhds hW) fun z hz => by
              change inv z = eψ.symm z
              dsimp only [inv]; by_cases hC : z ∈ C.map.target
              · rw [ite_eq_left hC]; exact (hagree_21 z ⟨hC, hz⟩).symm
              · rw [ite_eq_right hC])).contMDiffWithinAt,
      fun p hp u v => by
        have hcg : ∀ {a b : D₂.M}, a = b → ∀ (x₁ x₂ y₁ y₂ : Vec4), x₁ = x₂ → y₁ = y₂ →
            D₂.metric.form a x₁ y₁ = D₂.metric.form b x₂ y₂ := by
          rintro _ _ rfl _ _ _ _ rfl rfl; rfl
        rcases hp with hC | hW
        · have hmf : ∀ w : Vec4, (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (gmap : D₁.M → D₂.M) p w : Vec4) =
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) p w : Vec4) := fun w =>
            congrArg (fun L => (L w : Vec4)) ((hev_C p hC).mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
          exact (hcg (ite_eq_left hC) _ _ _ _ (hmf u) (hmf v)).trans (C.isometry.2.2 p hC u v)
        · have hmf : ∀ w : Vec4, (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (gmap : D₁.M → D₂.M) p w : Vec4) =
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ : D₁.M → D₂.M) p w : Vec4) := fun w =>
            congrArg (fun L => (L w : Vec4)) ((hev_W p hW).mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
          have hval : gmap p = eψ p := (hev_W p hW).self_of_nhds
          exact (hcg hval _ _ _ _ (hmf u) (hmf v)).trans (hiso_ψ.2.2 p (hW₁_sub hW) u v)⟩
    preserves_orient := fun p hp => by
      have hcg : ∀ {a b : D₂.M}, a = b → ∀ (x₁ x₂ : Vec4), x₁ = x₂ →
          D₂.metric.form a (D₂.orient.field a) x₁ = D₂.metric.form b (D₂.orient.field b) x₂ := by
        rintro _ _ rfl _ _ rfl; rfl
      rcases hp with hC | hW
      · have hmf : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (gmap : D₁.M → D₂.M) p (D₁.orient.field p) : Vec4) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) p (D₁.orient.field p) : Vec4) :=
          congrArg (fun L => (L (D₁.orient.field p) : Vec4)) ((hev_C p hC).mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
        exact (hcg (ite_eq_left hC) _ _ hmf).trans_lt (C.preserves_orient p hC)
      · have hmf : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (gmap : D₁.M → D₂.M) p (D₁.orient.field p) : Vec4) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ : D₁.M → D₂.M) p (D₁.orient.field p) : Vec4) :=
          congrArg (fun L => (L (D₁.orient.field p) : Vec4)) ((hev_W p hW).mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
        exact (hcg (hev_W p hW).self_of_nhds _ _ hmf).trans_lt (hori_ψ p (hW₁_sub hW))
    marking_sub := C.marking_sub.trans subset_union_left
    fixes_marking := fun s => (ite_eq_left (C.marking_sub (mem_range_self s))).trans (C.fixes_marking s)
    fixes_normal := fun s => by
      rw [(hev_C _ (C.marking_sub (mem_range_self s))).mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4))]
      exact C.fixes_normal s
    cauchy_source := hC1
    cauchy_target := hC2 }, rfl, fun p hp => ite_eq_left hp⟩

end CapExtension

end TruthMines.Core.Geometry.Lorentzian.MGHD
