import TruthMines.LebesgueUniversalCovering.KernelTypes
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.Compact

/-!
# Foundational Definitions for Lebesgue's Universal Covering Problem

This module defines the Euclidean plane `Plane = EuclideanSpace ℝ (Fin 2)`, explicit planar
isometries (rotations, reflections, and translations), support functions of compact sets,
planar bodies of constant width `1`, and Lebesgue's universal covering predicate `IsUniversalCover`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` inner product and metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma mkPt_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

@[simp] lemma mkPt_eta (p : Plane) : mkPt (p 0) (p 1) = p :=
  mkPt_ext rfl rfl

@[simp] lemma mkPt_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt (x₁ + x₂) (y₁ + y₂) = mkPt x₁ y₁ + mkPt x₂ y₂ :=
  mkPt_ext rfl rfl

@[simp] lemma mkPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt (x₁ - x₂) (y₁ - y₂) = mkPt x₁ y₁ - mkPt x₂ y₂ :=
  mkPt_ext rfl rfl

@[simp] lemma mkPt_neg (x y : ℝ) : mkPt (-x) (-y) = -mkPt x y :=
  mkPt_ext rfl rfl

@[simp] lemma mkPt_smul (a x y : ℝ) : mkPt (a * x) (a * y) = a • mkPt x y :=
  mkPt_ext rfl rfl

@[simp] lemma mkPt_zero_zero : mkPt 0 0 = (0 : Plane) :=
  mkPt_ext rfl rfl

lemma inner_eq_coords (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma norm_sq_eq_coords (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

lemma dist_sq_eq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_coords]
  rfl

/-- Measure-preserving continuous linear equivalence `Plane ≃L[ℝ] ℝ × ℝ`. -/
noncomputable def euc2EquivProd : Plane ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd }

@[simp] lemma euc2EquivProd_apply (p : Plane) : euc2EquivProd p = (p 0, p 1) := rfl
@[simp] lemma euc2EquivProd_symm_apply (q : ℝ × ℝ) :
    euc2EquivProd.symm q = mkPt q.1 q.2 := rfl

lemma measurePreserving_euc2EquivProd :
    MeasurePreserving euc2EquivProd volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

theorem volume_image_euc2EquivProd (S : Set Plane) :
    volume (euc2EquivProd '' S) = volume S := by
  have hmp := measurePreserving_euc2EquivProd
  let me : Plane ≃ᵐ (ℝ × ℝ) := euc2EquivProd.toHomeomorph.toMeasurableEquiv
  have hmp' : MeasurePreserving me volume volume := hmp
  have hpre : me ⁻¹' (euc2EquivProd '' S) = S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := euc2EquivProd.injective hxy
      rwa [← this]
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [← hmp'.measure_preimage_emb me.measurableEmbedding, hpre]

/-! ## Explicit Planar Orthogonal Isometries (Rotations, Reflections, Translations) -/

/-- Orthogonal linear transformation `(x, y) ↦ (c * x - s * (flip * y), s * x + c * (flip * y))`
followed by translation by `t`, packaged as an isometric equivalence `Plane ≃ᵢ Plane`.
When `flip = false` (sign `+1`), this is rotation by `(c, s)` plus translation `t`;
when `flip = true` (sign `-1`), it pre-reflects across the horizontal axis before rotating. -/
noncomputable def planarRigidMotion (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (flip : Bool) (t : Plane) : Plane ≃ᵢ Plane :=
  let sgn : ℝ := if flip then -1 else 1
  have hsgn : sgn ^ 2 = 1 := by cases flip <;> norm_num [sgn]
  let fwd (p : Plane) : Plane :=
    mkPt (c * p 0 - s * (sgn * p 1)) (s * p 0 + c * (sgn * p 1)) + t
  let bwd (q : Plane) : Plane :=
    let dx := q 0 - t 0
    let dy := q 1 - t 1
    mkPt (c * dx + s * dy) (sgn * (-s * dx + c * dy))
  { toFun := fwd
    invFun := bwd
    left_inv := fun p => by
      apply mkPt_ext
      · dsimp [fwd, bwd]
        have h1 : c * (c * p 0 - s * (sgn * p 1) + t 0 - t 0) +
            s * (s * p 0 + c * (sgn * p 1) + t 1 - t 1) = (c ^ 2 + s ^ 2) * p 0 := by ring
        rw [h1, hcs]; ring
      · dsimp [fwd, bwd]
        have h1 : sgn * (-s * (c * p 0 - s * (sgn * p 1) + t 0 - t 0) +
            c * (s * p 0 + c * (sgn * p 1) + t 1 - t 1)) =
            (c ^ 2 + s ^ 2) * (sgn ^ 2) * p 1 := by ring
        rw [h1, hcs, hsgn]; ring
    right_inv := fun q => by
      apply mkPt_ext
      · dsimp [fwd, bwd]
        have h1 : c * (c * (q 0 - t 0) + s * (q 1 - t 1)) -
            s * (sgn * (sgn * (-s * (q 0 - t 0) + c * (q 1 - t 1)))) + t 0 =
            (c ^ 2 + s ^ 2) * (q 0 - t 0) + s * (1 - sgn ^ 2) * (-s * (q 0 - t 0) + c * (q 1 - t 1)) + t 0 := by ring
        rw [h1, hcs, hsgn]; ring
      · dsimp [fwd, bwd]
        have h1 : s * (c * (q 0 - t 0) + s * (q 1 - t 1)) +
            c * (sgn * (sgn * (-s * (q 0 - t 0) + c * (q 1 - t 1)))) + t 1 =
            (c ^ 2 + s ^ 2) * (q 1 - t 1) - c * (1 - sgn ^ 2) * (-s * (q 0 - t 0) + c * (q 1 - t 1)) + t 1 := by ring
        rw [h1, hcs, hsgn]; ring
    isometry_toFun := by
      rw [isometry_iff_dist_eq]
      intro p q
      have hnonneg : 0 ≤ dist (fwd p) (fwd q) := dist_nonneg
      have hnonneg2 : 0 ≤ dist p q := dist_nonneg
      rw [← sq_eq_sq₀ hnonneg hnonneg2, dist_sq_eq_coords, dist_sq_eq_coords]
      dsimp [fwd]
      have hid : ((c * p 0 - s * (sgn * p 1) + t 0) - (c * q 0 - s * (sgn * q 1) + t 0)) ^ 2 +
          ((s * p 0 + c * (sgn * p 1) + t 1) - (s * q 0 + c * (sgn * q 1) + t 1)) ^ 2 =
          (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + sgn ^ 2 * (p 1 - q 1) ^ 2) := by ring
      rw [hid, hcs, hsgn]; ring }

/-- Adjoint direction of `planarRigidMotion c s _ flip 0` on a normal vector `n`:
`⟪planarRigidMotion c s hcs flip t p, n⟫ = ⟪p, adjointDir c s flip n⟫ + ⟪t, n⟫`. -/
noncomputable def adjointDir (c s : ℝ) (flip : Bool) (n : Plane) : Plane :=
  let sgn : ℝ := if flip then -1 else 1
  mkPt (c * n 0 + s * n 1) (sgn * (-s * n 0 + c * n 1))

lemma inner_planarRigidMotion (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (flip : Bool) (t p n : Plane) :
    ⟪planarRigidMotion c s hcs flip t p, n⟫ = ⟪p, adjointDir c s flip n⟫ + ⟪t, n⟫ := by
  rw [inner_eq_coords, inner_eq_coords, inner_eq_coords]
  dsimp [planarRigidMotion, adjointDir]
  ring

lemma norm_adjointDir (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (flip : Bool) (n : Plane) :
    ‖adjointDir c s flip n‖ = ‖n‖ := by
  have hsgn : (if flip then (-1 : ℝ) else 1) ^ 2 = 1 := by cases flip <;> norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_coords, norm_sq_eq_coords]
  dsimp [adjointDir]
  have hid : (c * n 0 + s * n 1) ^ 2 + ((if flip then (-1 : ℝ) else 1) * (-s * n 0 + c * n 1)) ^ 2 =
      (c ^ 2 + s ^ 2) * (n 0 ^ 2 + n 1 ^ 2) -
      (1 - (if flip then (-1 : ℝ) else 1) ^ 2) * (-s * n 0 + c * n 1) ^ 2 := by ring
  rw [hid, hcs, hsgn]; ring

/-! ## Diameter-One Sets, Support Functions, Constant-Width Bodies, and Universal Covers -/

/-- A planar set `S` has Euclidean diameter at most `1` if all pairwise distances in `S` are `≤ 1`. -/
def IsDiameterAtMostOne (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

lemma IsDiameterAtMostOne.image_isometry {S : Set Plane} (hS : IsDiameterAtMostOne S)
    (f : Plane ≃ᵢ Plane) : IsDiameterAtMostOne (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [f.isometry.dist_eq]
  exact hS x hx y hy

/-- **Lebesgue's Universal Cover Predicate (1914)**:
A subset `C ⊆ ℝ²` is a universal cover for planar sets of diameter at most `1` if every planar set
`S` satisfying `∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1` admits a planar rigid motion (isometry) `f`
mapping `S` into `C`. -/
def IsUniversalCover (C : Set Plane) : Prop :=
  ∀ S : Set Plane, IsDiameterAtMostOne S → ∃ f : Plane ≃ᵢ Plane, f '' S ⊆ C

lemma IsUniversalCover.mono {C₁ C₂ : Set Plane} (hsub : C₁ ⊆ C₂) (h₁ : IsUniversalCover C₁) :
    IsUniversalCover C₂ := by
  intro S hS
  rcases h₁ S hS with ⟨f, hf⟩
  exact ⟨f, hf.trans hsub⟩

/-- Support function `h_K(u) = sup_{x ∈ K} ⟪x, u⟫` of a planar set `K`. -/
noncomputable def supportFun (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x : Plane => ⟪x, u⟫) '' K)

lemma bddAbove_inner_image {K : Set Plane} (hK : IsCompact K) (u : Plane) :
    BddAbove ((fun x : Plane => ⟪x, u⟫) '' K) :=
  (hK.image (continuous_id.inner continuous_const)).bddAbove

lemma le_supportFun {K : Set Plane} (hK : IsCompact K) {x : Plane} (hx : x ∈ K) (u : Plane) :
    ⟪x, u⟫ ≤ supportFun K u :=
  le_csSup (bddAbove_inner_image hK u) ⟨x, hx, rfl⟩

lemma supportFun_le_iff {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K) (u : Plane) (c : ℝ) :
    supportFun K u ≤ c ↔ ∀ x ∈ K, ⟪x, u⟫ ≤ c := by
  unfold supportFun
  rw [csSup_le_iff (bddAbove_inner_image hK u) (hne.image _)]
  simp

lemma exists_mem_inner_eq_supportFun {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K)
    (u : Plane) : ∃ p ∈ K, ⟪p, u⟫ = supportFun K u := by
  have hci : IsCompact ((fun x : Plane => ⟪x, u⟫) '' K) :=
    hK.image (continuous_id.inner continuous_const)
  have hmem := hci.sSup_mem (hne.image _)
  rcases hmem with ⟨p, hp, hval⟩
  exact ⟨p, hp, hval⟩

lemma supportFun_add_le {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K) (u v : Plane) :
    supportFun K (u + v) ≤ supportFun K u + supportFun K v := by
  rw [supportFun_le_iff hne hK]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (le_supportFun hK hx u) (le_supportFun hK hx v)

lemma supportFun_smul {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K)
    {a : ℝ} (ha : 0 ≤ a) (u : Plane) :
    supportFun K (a • u) = a * supportFun K u := by
  rcases exists_mem_inner_eq_supportFun hne hK u with ⟨p, hp, hp_eq⟩
  apply le_antisymm
  · rw [supportFun_le_iff hne hK]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (le_supportFun hK hx u) ha
  · rw [← hp_eq, ← inner_smul_right]
    exact le_supportFun hK hp (a • u)

lemma continuous_supportFun {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K) :
    Continuous (supportFun K) := by
  rcases hK.isBounded.subset_closedBall (0 : Plane) with ⟨R, hR⟩
  have hR0 : 0 ≤ R := by
    rcases hne with ⟨x, hx⟩
    have h1 : dist x 0 ≤ R := hR hx
    exact le_trans dist_nonneg h1
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun v huv => ?_⟩
  have hnorm : ‖v - u‖ < ε / (R + 1) := by rwa [dist_eq_norm] at huv
  have hle1 : supportFun K v - supportFun K u ≤ R * ‖v - u‖ := by
    rw [sub_le_iff_le_add, supportFun_le_iff hne hK]
    intro x hx
    have hxu : ⟪x, v⟫ = ⟪x, u⟫ + ⟪x, v - u⟫ := by rw [← inner_add_right, add_sub_cancel]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcs : ⟪x, v - u⟫ ≤ ‖x‖ * ‖v - u‖ := real_inner_le_norm x (v - u)
    have h1 := le_supportFun hK hx u
    nlinarith [norm_nonneg (v - u)]
  have hle2 : supportFun K u - supportFun K v ≤ R * ‖v - u‖ := by
    rw [sub_le_iff_le_add, supportFun_le_iff hne hK]
    intro x hx
    have hxu : ⟪x, u⟫ = ⟪x, v⟫ + ⟪x, u - v⟫ := by rw [← inner_add_right, add_sub_cancel]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcs : ⟪x, u - v⟫ ≤ ‖x‖ * ‖u - v‖ := real_inner_le_norm x (u - v)
    rw [norm_sub_rev] at hcs
    have h1 := le_supportFun hK hx v
    nlinarith [norm_nonneg (v - u)]
  rw [Real.dist_eq, abs_lt]
  have hmul : R * ‖v - u‖ < ε := by
    have : R * ‖v - u‖ ≤ (R + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
    have hlt : (R + 1) * ‖v - u‖ < (R + 1) * (ε / (R + 1)) :=
      mul_lt_mul_of_pos_left hnorm (by linarith)
    rw [mul_div_cancel₀ _ (by linarith)] at hlt
    linarith
  constructor <;> linarith

lemma supportFun_image_planarRigidMotion {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (flip : Bool) (t n : Plane) :
    supportFun (planarRigidMotion c s hcs flip t '' K) n =
      supportFun K (adjointDir c s flip n) + ⟪t, n⟫ := by
  let f := planarRigidMotion c s hcs flip t
  have hne' : (f '' K).Nonempty := hne.image f
  have hK' : IsCompact (f '' K) := hK.image f.continuous
  apply le_antisymm
  · rw [supportFun_le_iff hne' hK']
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_planarRigidMotion]
    exact add_le_add_left (le_supportFun hK hx _) _
  · rcases exists_mem_inner_eq_supportFun hne hK (adjointDir c s flip n) with ⟨p, hp, hpeq⟩
    rw [← hpeq, ← inner_planarRigidMotion c s hcs flip t p n]
    exact le_supportFun hK' ⟨p, hp, rfl⟩ n

/-- A compact convex planar body `K` of constant width `1`. -/
structure IsConstantWidthOne (K : Set Plane) : Prop where
  nonempty : K.Nonempty
  isCompact : IsCompact K
  convex : Convex ℝ K
  diam_le_one : IsDiameterAtMostOne K
  width_one : ∀ u : Plane, ‖u‖ = 1 → supportFun K u + supportFun K (-u) = 1

lemma IsConstantWidthOne.image_planarRigidMotion {K : Set Plane} (hK : IsConstantWidthOne K)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (flip : Bool) (t : Plane) :
    IsConstantWidthOne (planarRigidMotion c s hcs flip t '' K) := by
  let f := planarRigidMotion c s hcs flip t
  refine
    { nonempty := hK.nonempty.image f
      isCompact := hK.isCompact.image f.continuous
      convex := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
        refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
        apply mkPt_ext
        · dsimp [f, planarRigidMotion]; cases flip <;> simp <;> linear_combination -t.ofLp 0 * hab
        · dsimp [f, planarRigidMotion]; cases flip <;> simp <;> linear_combination -t.ofLp 1 * hab
      diam_le_one := hK.diam_le_one.image_isometry f
      width_one := fun u hu => by
        rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact,
          supportFun_image_planarRigidMotion hK.nonempty hK.isCompact]
        have hadj_neg : adjointDir c s flip (-u) = -adjointDir c s flip u := by
          apply mkPt_ext <;> dsimp [adjointDir] <;> cases flip <;> simp <;> ring
        rw [hadj_neg, inner_neg_right]
        have hnorm : ‖adjointDir c s flip u‖ = 1 := by
          rw [norm_adjointDir c s hcs flip u, hu]
        have hw := hK.width_one (adjointDir c s flip u) hnorm
        linarith }

end TruthMines.LebesgueUniversalCovering
