/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalRestriction
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalPerturbation

/-! # Compact product of spheres, thin annulus, and actual small coefficients -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

open Set Filter Metric InnerProductSpace
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}

def radialQX (k : ℝ) (z : AngularAmbient i j) : ℝ := k^2*‖z.fst‖^2

def radialQY (z : AngularAmbient i j) : ℝ := ‖z.snd‖^2

theorem radialQX_smooth (k : ℝ) : ContDiff ℝ ∞ (radialQX (i:=i) (j:=j) k) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp (WithLp.fstL 2 ℝ (ZonalSpace (ZonalRadialSpace i))
    (ZonalSpace (ZonalRadialSpace j))).contDiff)

theorem radialQY_smooth : ContDiff ℝ ∞ (radialQY (i:=i) (j:=j)) :=
  (contDiff_norm_sq ℝ).comp (WithLp.sndL 2 ℝ (ZonalSpace (ZonalRadialSpace i))
    (ZonalSpace (ZonalRadialSpace j))).contDiff

def sphereProduct (k : ℝ) : Set (AngularAmbient i j) :=
  {z | radialQX k z=1 ∧ radialQY z=1}

def thinProduct (k δ : ℝ) : Set (AngularAmbient i j) :=
  {z | |radialQX k z-1|<δ ∧ |radialQY z-1|<δ}

def nonzeroProduct : Set (AngularAmbient i j) := {z | z.fst≠0 ∧ z.snd≠0}

theorem nonzeroProduct_open : IsOpen (nonzeroProduct (i:=i) (j:=j)) :=
  ((isOpen_ne : IsOpen {z : ZonalSpace (ZonalRadialSpace i) | z≠0}).preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
    ((isOpen_ne : IsOpen {z : ZonalSpace (ZonalRadialSpace j) | z≠0}).preimage (WithLp.sndL 2 ℝ _ _).continuous)

theorem sphereProduct_compact {k : ℝ} (hk : 0<k) : IsCompact (sphereProduct (i:=i) (j:=j) k) := by
  apply (isCompact_closedBall (0:AngularAmbient i j) (k⁻¹+1)).of_isClosed_subset
  · exact (isClosed_eq (radialQX_smooth k).continuous continuous_const).inter
      (isClosed_eq radialQY_smooth.continuous continuous_const)
  · intro z hz
    have hq : k^2*‖z.fst‖^2=1 := hz.1
    have hq' : ‖z.snd‖^2=1 := hz.2
    have hx : ‖z.fst‖=k⁻¹ := by
      have he : ‖z.fst‖^2=(k⁻¹)^2 := by
        rw [inv_pow,← one_div]
        exact (eq_div_iff (pow_ne_zero _ hk.ne')).2 (by simpa [mul_comm] using hq)
      exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hk.le)).1 he
    have hy : ‖z.snd‖=1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hq')
    rw [mem_closedBall,dist_zero_right]
    have hh : ‖z‖^2=(k⁻¹)^2+1 := by rw [WithLp.prod_norm_sq_eq_of_L2,hx,hy,one_pow]
    nlinarith [norm_nonneg z,inv_nonneg.mpr hk.le]

theorem thinProduct_open (k δ : ℝ) : IsOpen (thinProduct (i:=i) (j:=j) k δ) :=
  (isOpen_lt ((radialQX_smooth k).continuous.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (radialQY_smooth.continuous.sub continuous_const).abs continuous_const)

theorem thinProduct_nonzero {k δ : ℝ} (hδ : δ<1) :
    thinProduct (i:=i) (j:=j) k δ ⊆ nonzeroProduct := by
  intro z hz
  refine ⟨fun hx=>?_ ,fun hy=>?_⟩
  · have hh := hz.1
    simp [radialQX,hx] at hh
    linarith
  · have hh := hz.2
    simp [radialQY,hy] at hh
    linarith

theorem angularCircle_mem_sphereProduct {k : ℝ} (hk : 0<k) (z : ℝ × ℝ) :
    angularCircle i j k⁻¹ 1 z∈sphereProduct k := by
  constructor
  · rw [radialQX,angularCircle,WithLp.toLp_fst,zonalCircle_norm i (inv_nonneg.mpr hk.le)]
    field_simp
  · rw [radialQY,angularCircle,WithLp.toLp_snd,zonalCircle_norm j zero_le_one,one_pow]

/-- Two smooth cutoffs: a narrow one equal to one on the compact
sphere product and a broader one equal to one on the entire narrow
support. Both avoid the genuinely singular zero radial vectors. -/
theorem exists_zonal_cutoffs {k δ : ℝ} (hk : 0<k) (hδ : 0<δ) (hδ₁ : δ<1) :
    ∃ χ χ₀ : AngularAmbient i j→ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ⊆thinProduct k δ ∧
      (∀ z∈sphereProduct k,χ z=1) ∧
      ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ tsupport χ₀⊆nonzeroProduct ∧
      (∀ z∈tsupport χ,χ₀=ᶠ[𝓝 z] fun _=>1) := by
  have hsub : sphereProduct (i:=i) (j:=j) k⊆thinProduct k δ := by
    intro z hz
    change |radialQX k z-1|<δ ∧ |radialQY z-1|<δ
    rw [hz.1,hz.2]
    simp [hδ]
  obtain ⟨χ,hχ,hc,hs,hone⟩ := exists_compact_neighborhood_cutoff
    (sphereProduct_compact hk) (thinProduct_open k δ) hsub
  obtain ⟨χ₀,hχ₀,hc₀,hs₀,hone₀⟩ := exists_compact_neighborhood_cutoff hc
    nonzeroProduct_open (hs.trans (thinProduct_nonzero hδ₁))
  exact ⟨χ,χ₀,hχ,hc,hs,fun z hz=>(hone z hz).eq_of_nhds,hχ₀,hc₀,hs₀,hone₀⟩

private theorem norm_fstAngular_le :
    ‖WithLp.fstL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using WithLp.norm_fst_le (ZonalSpace (ZonalRadialSpace i)) z)

private theorem norm_sndAngular_le :
    ‖WithLp.sndL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using WithLp.norm_snd_le (ZonalSpace (ZonalRadialSpace i)) z)

/-- Pullback of small coefficients by a norm-one linear projection
preserves smallness up to the fixed inclusion factor. -/
private theorem lower_affine_norm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : α≤1) (A : X→L[ℝ] Y) (hA : ‖A‖≤1)
    (v : BoundedHolder Y ℝ m α) :
    ‖(BoundedHolder.affineHolder A 0 hA hα v).lowerHolder (Nat.zero_le m) hα‖≤
      2*‖v.lowerHolder (Nat.zero_le m) hα‖ := by
  have he : (BoundedHolder.affineHolder A 0 hA hα v).lowerHolder (Nat.zero_le m) hα =
      BoundedHolder.affineHolder A 0 hA hα (v.lowerHolder (Nat.zero_le m) hα) := by
    ext x
    simp only [BoundedHolder.coe_lowerHolder,BoundedHolder.affineHolder_apply]
  rw [he]
  exact BoundedHolder.norm_affineHolder_le _ _ _ _ _

theorem exists_angular_freeze (m : ℕ) (α : ℝ≥0) (hα : α<1) {k ε₁ ε₂ : ℝ}
    (hk : 0<k) (hε₁ : 0<ε₁) (hε₂ : 0<ε₂) :
    ∃ δ : ℝ,0<δ ∧ δ<1 ∧ ∃ a b : BoundedHolder (AngularAmbient i j) ℝ m α,
      ‖a.lowerHolder (Nat.zero_le m) hα.le‖≤ε₁ ∧ ‖b.lowerHolder (Nat.zero_le m) hα.le‖≤ε₂ ∧
      ∀ z∈thinProduct k δ,a z=1-radialQX k z ∧ b z=1-radialQY z := by
  obtain ⟨δ₁,hδ₁,hδ₁',a,ha,ha'⟩ := exists_radial_freeze
    (E:=ZonalSpace (ZonalRadialSpace i)) m α hα hk (half_pos hε₁)
  obtain ⟨δ₂,hδ₂,hδ₂',b,hb,hb'⟩ := exists_radial_freeze
    (E:=ZonalSpace (ZonalRadialSpace j)) m α hα zero_lt_one (half_pos hε₂)
  let A := WithLp.fstL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))
  let B := WithLp.sndL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,(min_le_left _ _).trans_lt hδ₁',
    BoundedHolder.affineHolder A 0 norm_fstAngular_le hα.le a,
    BoundedHolder.affineHolder B 0 norm_sndAngular_le hα.le b,?_ ,?_ ,?_⟩
  · exact (lower_affine_norm hα.le A norm_fstAngular_le a).trans (by linarith)
  · exact (lower_affine_norm hα.le B norm_sndAngular_le b).trans (by linarith)
  · intro z hz
    constructor
    · simp only [BoundedHolder.affineHolder_apply,add_zero,radialQX]
      exact ha' _ (hz.1.le.trans (min_le_left _ _))
    · simp only [BoundedHolder.affineHolder_apply,add_zero,radialQY]
      change b z.snd=1-‖z.snd‖^2
      have hh : |‖z.snd‖^2-1|≤δ₂ := hz.2.le.trans (min_le_right _ _)
      simpa using hb' z.snd (by simpa using hh)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
