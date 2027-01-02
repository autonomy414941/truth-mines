/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHorizonCollar
public import TruthMines.Results.BlackRingRigidity.RingGlobalAction
public import TruthMines.Results.MyersPerryRigidity.PeriodicConstruction
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic centralizer flow on the toroidal horizon collar and global assembly
of smooth stationary Hawking rigidity for balanced 5D black rings. -/

@[expose] public noncomputable section
open Set Matrix Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.ODE
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity
  (coords translate stationaryOn TimeInvariant StationaryKilling)
open TruthMines.Results.MyersPerryRigidity.Multiplier (Patch)
open TruthMines.Results.MyersPerryRigidity.Radial (zeroTime zero_tr time_zero)
open TruthMines.Results.MyersPerryRigidity.HorizonTube (translate_rate)
open TruthMines.Results.MyersPerryRigidity.Returns
  (Scale Rise Frame jet base jet_scale move move_base move_comp velocity mark variation_on
   frame_bound sample Data query combine identity_preserves correct_parameter
   timeField)

namespace TruthMines.Results.BlackRingRigidity.RingHorizonCollar
open RingModel RingComparison Toroidal RingRegularShell RingHorizonSurface

private theorem one_lt_inv' {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) : 1 < ν⁻¹ :=
  (one_lt_inv₀ hν).mpr hν1

section ProductGeometry
variable {ν δ : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {V : VecField5} {x : Vec5}

namespace tSignedTube
variable (T : tSignedTube ν)

theorem connected (hν : 0 < ν) (hν1 : ν < 1) : IsPreconnected T.region := by
  let S := Ioo (-T.width) T.width ×ˢ tHorizon ν
  have he : T.region = T.chart '' S := by
    refine Subset.antisymm (fun y hy => ⟨T.inverse y, T.inverse_mem hy, T.right hy⟩) ?_
    exact T.coordinates.image_subset
  rw [he]
  exact (isPreconnected_Ioo.prod (connected_tHorizon hν hν1)).image _ T.smooth_chart.continuousOn

theorem compact_level (hν : 0 < ν) (hν1 : ν < 1) {s : ℝ}
    (hs : s ∈ Ioo (-T.width) T.width) :
    ∃ K, IsCompact K ∧ K ⊆ T.region ∧
      ∀ y ∈ T.region, T.param y = s → zeroTime y ∈ K := by
  let H := fun p => zeroTime (T.chart (s, p))
  have hh : ContinuousOn H (tLevel ν 1) :=
    MyersPerryRigidity.Radial.smooth_zero.continuous.comp_continuousOn
      (T.smooth_chart.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hp => ⟨hs, hp.2⟩))
  refine ⟨H '' tLevel ν 1,
    (compact_tLevel hν zero_lt_one (one_lt_inv' hν hν1)).image_of_continuousOn hh, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact T.stable _ (T.coordinates ⟨hs, hp.2⟩)
  · intro y hy he
    have hp := T.base hy
    refine ⟨zeroTime (T.foot y), ⟨time_zero _, (zero_tLevel ν _).trans hp⟩, ?_⟩
    change zeroTime (T.chart (s, translate (-(T.foot y 0)) (T.foot y))) = zeroTime y
    rw [← he, ← T.time hy, zero_tr]

end tSignedTube

namespace tHorizonTube
variable (T : tHorizonTube ν m V δ)

def productForm (x u v : Vec5) : ℝ :=
  fderiv ℝ T.param x u * fderiv ℝ T.param x v +
  T.sectionForm (T.foot x) (fderiv ℝ T.foot x u) (fderiv ℝ T.foot x v)

def productMetric : Sym2Field5 :=
  fun x i j => T.productForm x (basisVec5 i) (basisVec5 j)

private def bilinear (x : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (T.productForm x)
    (by intros; simp only [productForm, sectionForm, map_add, bilinForm5_add_left]; ring)
    (by intros; simp only [productForm, sectionForm, map_smul, bilinForm5_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [productForm, sectionForm, map_add, bilinForm5_add_right, bilinForm5_add_left]; ring)
    (by intros; simp only [productForm, sectionForm, map_smul, bilinForm5_smul_right, bilinForm5_smul_left, smul_eq_mul]; ring)

theorem pair_product (x u v : Vec5) :
    bilinForm5 (T.productMetric x) u v = T.productForm x u v :=
  MyersPerryRigidity.Form.represent (T.bilinear x) u v

theorem positive_product {B : tHorizonTube ν (g ∘ coords) V δ}
    (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hx : x ∈ B.region) (v : Vec5) (hv : v ≠ 0) :
    0 < bilinForm5 (B.productMetric x) v v := by
  rw [B.pair_product, productForm]
  by_cases hi : fderiv ℝ B.foot x v = 0
  · have hs : fderiv ℝ B.param x v ≠ 0 := fun hh => hv (B.separated hx hh hi)
    simpa [hi, sectionForm, bilinForm5] using mul_self_pos.mpr hs
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
    (B.positive_sectionForm h (B.base hx) _ (B.foot_tangent hν hν1 hx v) hi)

theorem symmetric_product {B : tHorizonTube ν (g ∘ coords) V δ}
    (h : StationaryVacuum ν g U) (hx : x ∈ B.region) :
    (B.productMetric x).IsSymm := by
  have hs : ((g ∘ coords) (B.foot x)).IsSymm := h.symmetric _
    (h.covers _ (show rho ν (coords (B.foot x)) = 1 from B.base hx).ge)
  ext i j
  simp only [transpose_apply, productMetric, productForm, sectionForm]
  rw [bilinForm5_symm hs (fderiv ℝ B.foot x (basisVec5 j)) (fderiv ℝ B.foot x (basisVec5 i))]
  ring

theorem det_product {B : tHorizonTube ν (g ∘ coords) V δ}
    (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U) (hx : x ∈ B.region) :
    (B.productMetric x).det ≠ 0 :=
  MyersPerryRigidity.Form.nonsingular (B.positive_product hν hν1 h hx)

theorem product_patch {B : tHorizonTube ν (g ∘ coords) V δ}
    (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U) :
    Patch B.productMetric B.region := by
  refine ⟨B.open_region, fun i j => ?_, fun _ hx => B.symmetric_product h hx,
    fun _ hx => B.det_product hν hν1 h hx⟩
  have hd (v : Vec5) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ B.foot y v) B.region :=
    (B.foot_smooth.fderiv_of_isOpen B.open_region (by simp)).clm_apply contDiffOn_const
  have he (v : Vec5) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ B.param y v) B.region :=
    (B.param_smooth.fderiv_of_isOpen B.open_region (by simp)).clm_apply contDiffOn_const
  have hn : ContDiffOn ℝ ∞ (fun y => B.N (B.foot y)) B.region :=
    B.smooth_N.comp B.foot_smooth (fun _ hx => B.base hx)
  have hp (a b) := (h.toIK.smooth a b).comp B.foot_smooth
    (fun _ hx => h.covers _ (show rho ν (coords (B.foot _)) = 1 from B.base hx).ge)
  have hb {X Y : VecField5} (hu : ContDiffOn ℝ ∞ X B.region)
      (hv : ContDiffOn ℝ ∞ Y B.region) :
      ContDiffOn ℝ ∞ (fun y => bilinForm5 ((g ∘ coords) (B.foot y)) (X y) (Y y)) B.region :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hp a b).mul (smoothComponent5 hu a)).mul (smoothComponent5 hv b)
  exact ((he _).mul (he _)).add ((hb (hd _) (hd _)).add ((hb (hd _) hn).mul (hb (hd _) hn)))

theorem symm_of_foot {B : tHorizonTube ν (g ∘ coords) V δ} {F : VecField5}
    (hf : ContDiffOn ℝ ∞ F B.region) (hm : MapsTo F B.region B.region)
    (hs : ∀ y ∈ B.region, B.param (F y) = B.param y)
    (he : ∀ y ∈ B.region, B.foot (F y) = F (B.foot y))
    (hp : ∀ p ∈ tHorizon ν, ∀ u v, B.sectionForm (F p) (fderiv ℝ F p u) (fderiv ℝ F p v) =
      B.sectionForm p u v) :
    MyersPerryRigidity.Rigid.Preserves B.productMetric B.region F := by
  refine ⟨hf, hm, fun y hy u v => ?_⟩
  have hd (z) (hz : z ∈ B.region) :=
    (hf.contDiffAt (B.open_region.mem_nhds hz)).differentiableAt (by simp)
  have hs' : B.param ∘ F =ᶠ[𝓝 y] B.param := by
    filter_upwards [B.open_region.mem_nhds hy] with z hz
    exact hs z hz
  have he' : B.foot ∘ F =ᶠ[𝓝 y] F ∘ B.foot := by
    filter_upwards [B.open_region.mem_nhds hy] with z hz
    exact he z hz
  have hs'' := hs'.fderiv_eq (𝕜 := ℝ)
  have he'' := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (B.diff_param (hm hy)) (hd y hy)] at hs''
  rw [fderiv_comp _ (B.diff_foot (hm hy)) (hd y hy),
    fderiv_comp _ (hd _ (B.contains (B.base hy))) (B.diff_foot hy)] at he''
  have hd₁ (w) : fderiv ℝ B.param (F y) (fderiv ℝ F y w) = fderiv ℝ B.param y w :=
    DFunLike.congr_fun hs'' w
  have hd₂ (w) : fderiv ℝ B.foot (F y) (fderiv ℝ F y w) =
      fderiv ℝ F (B.foot y) (fderiv ℝ B.foot y w) :=
    DFunLike.congr_fun he'' w
  simp only [B.pair_product, productForm, hd₁, hd₂, he _ hy, hp _ (B.base hy)]

theorem product_flow {B : tHorizonTube ν (g ∘ coords) V δ} (t : ℝ) :
    MyersPerryRigidity.Rigid.Preserves B.productMetric B.region (B.flow t) :=
  B.symm_of_foot (B.smooth_flow.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨mem_univ t, hx⟩)) (B.stays _) (fun _ hx => B.param_flow _ hx)
      (fun _ hx => B.flow_foot _ hx) (fun _ hp => B.flow_sectionForm t hp)

theorem product_time {B : tHorizonTube ν (g ∘ coords) V δ}
    (h : StationaryVacuum ν g U) (t : ℝ) :
    MyersPerryRigidity.Rigid.Preserves B.productMetric B.region (translate t) := by
  apply B.symm_of_foot (F := translate t) (contDiffOn_id.add contDiffOn_const) (B.stable _)
    (fun _ hx => B.time_param hx _) (fun _ hx => B.time_foot hx _)
  intro p hp u v
  rw [translate_rate]
  exact B.time_sectionForm h t hp u v

end tHorizonTube
end ProductGeometry
end TruthMines.Results.BlackRingRigidity.RingHorizonCollar

namespace TruthMines.Results.BlackRingRigidity.RingPeriodicSeed
open RingModel RingComparison Toroidal RingRegularShell RingHorizonSurface RingHorizonCollar

private theorem one_lt_inv {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) : 1 < ν⁻¹ :=
  (one_lt_inv₀ hν).mpr hν1

section CentralizerReturns
variable {ν : ℝ}

structure tTube (ν : ℝ) extends tSignedTube ν where
  physical : Sym2Field5
  auxiliary : Sym2Field5
  regular : Patch auxiliary region
  regular_phys : Patch physical region
  positive : ∀ x ∈ region, ∀ u : Vec5, u ≠ 0 → 0 < bilinForm5 (auxiliary x) u u
  orbit : ℝ → VecField5

namespace tReturns
variable {D : tTube ν} {F G X Y : VecField5} {Φ Ψ : ℝ → VecField5} {x : Vec5}

def commute (D : tTube ν) (F G : VecField5) : Prop :=
  ∀ x ∈ D.region, F (G x) = G (F x)

structure Motion (D : tTube ν) (F : VecField5) : Prop
    extends MyersPerryRigidity.Rigid.Preserves D.auxiliary D.region F where
  param : ∀ x ∈ D.region, D.param (F x) = D.param x
  isometry : ∀ x ∈ D.region, 0 < D.param x → ∀ u v,
    bilinForm5 (D.physical (F x)) (fderiv ℝ F x u) (fderiv ℝ F x v) =
      bilinForm5 (D.physical x) u v
  time : ∀ t, commute D F (translate t)
  along : ∀ t, commute D F (D.orbit t)

structure Central (D : tTube ν) (F : VecField5) : Prop extends Motion D F where
  all : ∀ G, Motion D G → commute D F G

def generates (D : tTube ν) (X : VecField5) (Φ : ℝ → VecField5) : Prop :=
  MyersPerryRigidity.Flow.Solves X D.region Φ ∧ ∀ t, Central D (Φ t)

def direction (D : tTube ν) (X : VecField5) : Prop := ∃ Φ, generates D X Φ

theorem Motion.diff (d : Motion D F) (hx : x ∈ D.region) : DifferentiableAt ℝ F x :=
  (d.smooth.contDiffAt (D.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem Motion.comp (df : Motion D F) (dg : Motion D G) : Motion D (F ∘ G) := by
  have hd (y) (hy : y ∈ D.region) :
      fderiv ℝ (F ∘ G) y = (fderiv ℝ F (G y)).comp (fderiv ℝ G y) :=
    fderiv_comp y (df.diff (dg.maps hy)) (dg.diff hy)
  refine ⟨⟨df.smooth.comp dg.smooth dg.maps, df.maps.comp dg.maps, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy u v
    simp only [hd y hy, ContinuousLinearMap.comp_apply, Function.comp_apply,
      df.metric _ (dg.maps hy), dg.metric _ hy]
  · intro y hy
    exact (df.param _ (dg.maps hy)).trans (dg.param _ hy)
  · intro y hy hp u v
    have hp' : 0 < D.param (G y) := hp.trans_eq (dg.param _ hy).symm
    simp only [hd y hy, ContinuousLinearMap.comp_apply, Function.comp_apply,
      df.isometry _ (dg.maps hy) hp', dg.isometry _ hy hp]
  · intro t y hy
    simp only [Function.comp_apply, dg.time t _ hy, df.time t _ (dg.maps hy)]
  · intro t y hy
    simp only [Function.comp_apply, dg.along t _ hy, df.along t _ (dg.maps hy)]

theorem Central.comp (df : Central D F) (dg : Central D G) : Central D (F ∘ G) := by
  refine ⟨df.toMotion.comp dg.toMotion, fun H hh y hy => ?_⟩
  simp only [Function.comp_apply, dg.all H hh y hy, df.all H hh _ (dg.maps hy)]

theorem central_id (D : tTube ν) : Central D id := by
  refine ⟨⟨⟨contDiffOn_id, mapsTo_id _, ?_⟩, fun _ _ => rfl, ?_,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  · intro _ _ _ _; rw [fderiv_id]; rfl
  · intro _ _ _ _ _; rw [fderiv_id]; rfl

theorem direction.smooth (h : direction D X) : ContDiffOn ℝ ∞ X D.region :=
  h.choose_spec.1.smooth

theorem direction.zero (D : tTube ν) : direction D 0 := by
  refine ⟨fun _ => id, ⟨D.open_region, contDiffOn_const, fun _ => mapsTo_id _,
    fun _ _ => rfl, fun _ _ _ => hasDerivAt_const _ _⟩, fun _ => central_id D⟩

theorem generates.natural (h : generates D X Φ) (hg : Motion D G) (hx : x ∈ D.region) :
    fderiv ℝ G x (X x) = X (G x) := by
  have hd := h.1.ode x hx 0
  rw [h.1.initial x hx] at hd
  have dg : HasFDerivAt G (fderiv ℝ G x) (Φ 0 x) := by
    rw [h.1.initial _ hx]; exact (hg.diff hx).hasFDerivAt
  have hd' := dg.comp_hasDerivAt 0 hd
  have he : G ∘ (fun s => Φ s x) = fun s => Φ s (G x) :=
    funext fun s => ((h.2 s).all _ hg _ hx).symm
  rw [he] at hd'
  have hv := h.1.ode (G x) (hg.maps hx) 0
  rw [h.1.initial _ (hg.maps hx)] at hv
  exact hd'.unique hv

theorem generates.scale (h : generates D X Φ) (c : ℝ) :
    generates D (c • X) (fun t => Φ (t * c)) := by
  refine ⟨⟨D.open_region, h.1.smooth.const_smul c, fun _ => h.1.maps _,
    fun y hy => by rw [zero_mul, h.1.initial y hy], ?_⟩, fun _ => h.2 _⟩
  intro y hy t
  have ht : HasDerivAt (fun s => s * c) c t := by
    simpa using (hasDerivAt_id' t).mul_const c
  exact (h.1.ode _ hy (t * c)).scomp t ht

private theorem product_rate (h : generates D X Φ) {y : ℝ → Vec5} {v : Vec5} {t : ℝ}
    (hy : HasDerivAt y v t) (hi : y t ∈ D.region) :
    HasDerivAt (fun s => Φ s (y s))
      (X (Φ t (y t)) + fderiv ℝ (Φ t) (y t) v) t := by
  let A := fun p : ℝ × Vec5 => Φ p.1 p.2
  have ho : IsOpen ((univ : Set ℝ) ×ˢ D.region) := isOpen_univ.prod D.open_region
  have ha : HasFDerivAt A (fderiv ℝ A (t, y t)) (t, y t) :=
    ((h.1.joint.contDiffAt (ho.mem_nhds ⟨mem_univ _, hi⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have he : fderiv ℝ A (t, y t) (1, 0) = X (Φ t (y t)) := by
    have hs := ha.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y t)))
    exact hs.unique (h.1.ode _ hi t)
  have hd := (h.2 t).toMotion.diff hi
  have hw : fderiv ℝ A (t, y t) (0, v) = fderiv ℝ (Φ t) (y t) v :=
    DFunLike.congr_fun ((ha.comp (y t) ((hasFDerivAt_const t (y t)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (y t)))).unique hd.hasFDerivAt) v
  have h₁ := ha.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)
  apply h₁.congr_deriv
  change fderiv ℝ A (t, y t) (1, v) = _
  rw [← he, ← hw, ← map_add]
  simp

theorem generates.add (hf : generates D X Φ) (hg : generates D Y Ψ) :
    generates D (X + Y) (fun t => Φ t ∘ Ψ t) := by
  refine ⟨⟨D.open_region, hf.1.smooth.add hg.1.smooth,
    fun t => (hf.1.maps t).comp (hg.1.maps t), ?_, ?_⟩, fun t => (hf.2 t).comp (hg.2 t)⟩
  · intro y hy
    simp only [Function.comp_apply, hg.1.initial y hy, hf.1.initial y hy]
  · intro y hy t
    have hk := product_rate hf (hg.1.ode _ hy t) (hg.1.maps t hy)
    rw [hg.natural (hf.2 t).toMotion (hg.1.maps t hy)] at hk
    exact hk

theorem direction.add (hf : direction D X) (hg : direction D Y) : direction D (X + Y) := by
  obtain ⟨Φ, hΦ⟩ := hf; obtain ⟨Ψ, hΨ⟩ := hg; exact ⟨_, hΦ.add hΨ⟩

theorem direction.scale (hf : direction D X) (c : ℝ) : direction D (c • X) := by
  obtain ⟨Φ, hΦ⟩ := hf; exact ⟨_, hΦ.scale c⟩

def fields (D : tTube ν) : Submodule ℝ VecField5 where
  carrier := {X | direction D X}
  zero_mem' := direction.zero D
  add_mem' := fun h g => direction.add h g
  smul_mem' := fun c _ h => direction.scale h c

theorem direction.diff (d : direction D X) (hx : x ∈ D.region) : DifferentiableAt ℝ X x :=
  (d.smooth.contDiffAt (D.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem jet_add (d : direction D X) (e : direction D Y) (hx : x ∈ D.region) :
    jet (X + Y) x = jet X x + jet Y x := by
  simp only [jet, fderiv_add (d.diff hx) (e.diff hx)]; rfl

def record (D : tTube ν) (p : D.region) : fields D →ₗ[ℝ] Frame where
  toFun f := jet f.val p.val
  map_add' := fun f g => jet_add f.property g.property p.property
  map_smul' := fun a f => jet_scale f.val p.val a

def W (D : tTube ν) (p : D.region) : Submodule ℝ Frame := LinearMap.range (record D p)

theorem jet_mem (D : tTube ν) (p : D.region) (h : direction D X) : jet X p ∈ W D p :=
  ⟨⟨X, h⟩, rfl⟩

private theorem split_linear {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    (f : A →ₗ[ℝ] B) : ∃ s : f.range →ₗ[ℝ] A, ∀ w, f (s w) = w.val := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨s, fun w => congrArg Subtype.val (DFunLike.congr_fun hs w)⟩

theorem section_exists (D : tTube ν) (p : D.region) :
    ∃ σ : W D p →ₗ[ℝ] fields D, ∀ w, jet (σ w).val p = w.val :=
  split_linear (record D p)

private theorem project_sub {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (B : Submodule ℝ A) :
    ∃ P : A →L[ℝ] B, ∀ w : B, P w = w := by
  obtain ⟨P, hP⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  exact ⟨P.toContinuousLinearMap, fun w => DFunLike.congr_fun hP w⟩

theorem projection_exists (D : tTube ν) (p : D.region) :
    ∃ P : Frame →L[ℝ] W D p, ∀ w : W D p, P w = w :=
  project_sub (W D p)

end tReturns
end CentralizerReturns

section FamilyAndDetection
variable {ν : ℝ}
open MyersPerryRigidity.Flow (Conserved Solves run)
open MyersPerryRigidity.Rigid (Preserves fixedJets)
open MyersPerryRigidity.Returns (Query model limitSet)

namespace tReturns
variable {D : tTube ν}

section SmoothFamily
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (σ : Q →ₗ[ℝ] fields D)

theorem smooth_family :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => (σ p.1).val p.2) (univ ×ˢ D.region) := by
  let b := Module.finBasis ℝ Q
  have he : (fun p : Q × Vec5 => (σ p.1).val p.2) =
      fun p => ∑ i, b.coord i p.1 • (σ (b i)).val p.2 := by
    funext p
    have hh := congrArg σ (b.sum_repr p.1)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    conv_lhs => rw [← hh]
    simp [Module.Basis.coord_apply]
  rw [he]
  refine ContDiffOn.sum fun i _ => ?_
  have hx : direction D (σ (b i)).val := (σ (b i)).property
  have hy : ContDiff ℝ ∞ (b.coord i) := (b.coord i).toContinuousLinearMap.contDiff
  exact (hy.comp contDiff_fst).contDiffOn.smul (hx.smooth.comp contDiffOn_snd
    (fun _ hx => hx.2))

def family (w : Q) : ℝ → VecField5 :=
  (show direction D (σ w).val from (σ w).property).choose

omit [FiniteDimensional ℝ Q] in
theorem family_generates (w : Q) : generates D (σ w).val (family σ w) :=
  (show direction D (σ w).val from (σ w).property).choose_spec

def expMap (w : Q) := family σ w 1

theorem smooth_expMap :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => expMap σ p.1 p.2) (univ ×ˢ D.region) := by
  let I0 := Ioo (-2 : ℝ) 2
  let V := (univ : Set ℝ) ×ˢ D.region ×ˢ (univ : Set Q)
  let f := fun p : ℝ × Vec5 × Q => (σ p.2.2).val p.2.1
  let Φ := fun (s s₀ : ℝ) (x : Vec5) (w : Q) => family σ w (s - s₀) x
  have ho : IsOpen V := isOpen_univ.prod (D.open_region.prod isOpen_univ)
  have hf : ContDiffOn ℝ ∞ f V := (smooth_family σ).comp
    (contDiffOn_snd.snd.prodMk contDiffOn_snd.fst) (fun _ hx => ⟨mem_univ _, hx.2.1⟩)
  have hd {s s₀ : ℝ} {x : Vec5} {w : Q} (_ : s ∈ I0) (_ : s₀ ∈ I0)
      (hx : x ∈ D.region) (_ : w ∈ univ) :
      HasDerivAt (fun z => Φ z s₀ x w) (f (s, Φ s s₀ x w, w)) s := by
    simpa [Φ, f, Function.comp_def] using
      ((family_generates σ w).1.ode x hx (s - s₀)).scomp s ((hasDerivAt_id' s).sub_const s₀)
  have hs := contDiffOn_flow_of_hasDerivAt (Φ := Φ) (by simp) le_rfl ho hf
    D.open_region isOpen_univ (fun {_ _ _ w} _ _ hx _ =>
      ⟨mem_univ _, (family_generates σ w).1.maps _ hx, mem_univ _⟩)
    (fun {_ _ w} _ hx _ => by simp [Φ, (family_generates σ w).1.initial _ hx]) hd
  have H : ContDiffOn ℝ ∞
      (fun p : Q × Vec5 => ((1 : ℝ), (0 : ℝ), p.2, p.1)) (univ ×ˢ D.region) := by fun_prop
  have hh := hs.comp H (fun _ hx => ⟨by norm_num [I0], by norm_num [I0], hx.2, mem_univ _⟩)
  simpa only [Φ, Function.comp_def, sub_zero, expMap] using hh

omit [FiniteDimensional ℝ Q] in
theorem exp_line (w : Q) (s : ℝ) :
    EqOn (expMap σ (s • w)) (family σ w s) D.region := by
  intro x hx
  have hb := ((family_generates σ w).scale s).1
  have ha := (family_generates σ (s • w)).1
  have he : (σ (s • w)).val = s • (σ w).val := by rw [map_smul]; rfl
  rw [he] at ha
  have h := ha.agree (f := fun t => family σ w (t * s) x) hx
    (fun t _ => ⟨hb.ode _ hx t, hb.maps _ hx⟩) (hb.initial _ hx) 1
  simpa only [one_mul, expMap] using h

omit [FiniteDimensional ℝ Q] in
theorem exp_zero : EqOn (expMap σ 0) id D.region := by
  intro x hx
  simpa only [id_eq, zero_smul, (family_generates σ 0).1.initial _ hx] using exp_line σ 0 0 hx

omit [FiniteDimensional ℝ Q] in
theorem move_zero {x : Vec5} (hx : x ∈ D.region) :
    move (expMap σ 0) (base x) = base x := by
  have he := (exp_zero σ).eventuallyEq_of_mem (D.open_region.mem_nhds hx)
  rw [move_base, jet, exp_zero σ hx, he.fderiv_eq, fderiv_id]
  rfl

omit [FiniteDimensional ℝ Q] in
theorem line_rate {x : Vec5} (hx : x ∈ D.region) (w : Q) :
    HasDerivAt (fun s : ℝ => move (expMap σ (s • w)) (base x)) (jet (σ w).val x) 0 := by
  have d := (family_generates σ w).1
  have h₀ := d.ode _ hx 0
  rw [d.initial _ hx] at h₀
  obtain ⟨hi, hd⟩ := d.variational hx 0
  rw [d.initial _ hx, hi, ContinuousLinearMap.comp_id] at hd
  refine (h₀.prodMk hd).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have he := (exp_line σ w s).eventuallyEq_of_mem (D.open_region.mem_nhds hx)
  dsimp only
  rw [move_base, jet, exp_line σ w s hx, he.fderiv_eq]

theorem smooth_derivative :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => fderiv ℝ (expMap σ p.1) p.2) (univ ×ˢ D.region) := by
  let f := fun p : Q × Vec5 => expMap σ p.1 p.2
  have ho : IsOpen ((univ : Set Q) ×ˢ D.region) := isOpen_univ.prod D.open_region
  let L := ContinuousLinearMap.inr ℝ Q Vec5
  have h := ((smooth_expMap σ).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_comp
    (contDiffOn_const (c := L))
  apply h.congr
  intro p hp
  have hd : DifferentiableAt ℝ f (p.1, p.2) :=
    ((smooth_expMap σ).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hh : HasFDerivAt (fun y => (p.1, y)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  exact (hd.hasFDerivAt.comp p.2 hh).fderiv

def frames (D : tTube ν) : Set Frame := {j | j.1 ∈ D.region}

theorem smooth_move :
    ContDiffOn ℝ ∞ (fun q : Q × Frame => move (expMap σ q.1) q.2) (univ ×ˢ frames D) := by
  let A := fun p : Q × Frame => (p.1, p.2.1)
  have ha : ContDiffOn ℝ ∞ A (univ ×ˢ frames D) := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hm : MapsTo A (univ ×ˢ frames D) (univ ×ˢ D.region) := fun _ hx => ⟨hx.1, hx.2⟩
  exact ((smooth_expMap σ).comp ha hm).prodMk
    (((smooth_derivative σ).comp ha hm).clm_comp contDiffOn_snd.snd)

end SmoothFamily

theorem compact_samples {K : Set Vec5} {F G : ℕ → VecField5} {x : Vec5}
    (hk : IsCompact K) (hi : K ⊆ D.region) (hx : x ∈ K)
    (hf : ∀ n, Motion D (F n)) (hg : ∀ n, Motion D (G n))
    (h₁ : ∀ n, F n x ∈ K) (h₂ : ∀ n, G n (F n x) ∈ K) :
    ∃ (j : Frame × Frame) (φ : ℕ → ℕ), StrictMono φ ∧ j.1.1 ∈ D.region ∧ j.2.1 ∈ D.region ∧
      Tendsto (fun n => sample (F (φ n)) (G (φ n)) x) atTop (𝓝 j) := by
  obtain ⟨C, hC⟩ := frame_bound D.regular D.positive hk hi ⟨_, hx⟩
  let J := K ×ˢ Metric.closedBall (0 : Vec5 →L[ℝ] Vec5) C
  have hc : IsCompact J := hk.prod (isCompact_closedBall _ _)
  have hb {f : VecField5} (hm : Motion D f) {y} (hy : y ∈ K) (hz : f y ∈ K) : jet f y ∈ J :=
    ⟨hz, by rw [Metric.mem_closedBall, dist_zero_right]; exact hC _ hm.toPreserves _ hy hz⟩
  have hm (n) : sample (F n) (G n) x ∈ J ×ˢ J :=
    ⟨hb (hf n) hx (h₁ n), hb (hg n) (h₁ n) (h₂ n)⟩
  obtain ⟨j, hj, φ, hφ, ht⟩ := (hc.prod hc).tendsto_subseq hm
  exact ⟨j, φ, hφ, hi hj.1.1, hi hj.2.1, ht⟩

theorem recurrence {K : Set Vec5} {F G : ℕ → VecField5} {x : Vec5}
    (hk : IsCompact K) (hi : K ⊆ D.region) (hx : x ∈ K)
    (hf : ∀ n, Motion D (F n)) (hg : ∀ n, Motion D (G n))
    (hm : ∀ n, F n x ∈ K) (hinv : ∀ n, EqOn (G n ∘ F n) id D.region) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => jet (G (φ n) ∘ F (φ (n + 1))) x) atTop (𝓝 (base x)) := by
  have hm' (n) : G n (F n x) ∈ K := by
    rw [show G n (F n x) = x from hinv n (hi hx)]
    exact hx
  obtain ⟨j, φ, hφ, h₁, h₂, hl⟩ := compact_samples hk hi hx hf hg hm hm'
  obtain ⟨H, hH⟩ := model D.regular h₁ (j := j.2) h₂
  have hc : ContinuousAt H (query (j, j)) := hH.self_of_nhds.1.continuousAt
  have hq : Continuous query := by unfold query; fun_prop
  have hc' : ContinuousAt (combine H) (j, j) := by
    have hd := hc.comp hq.continuousAt
    exact hd.fst.prodMk (hd.snd.clm_comp (by fun_prop))
  let a := fun n => sample (F (φ n)) (G (φ n)) x
  have hr (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
      Tendsto (fun n => jet (G (φ n) ∘ F (φ (ψ n))) x) atTop (𝓝 (combine H (j, j))) := by
    have ha : Tendsto (fun n => (a n, a (ψ n))) atTop (𝓝 (j, j)) :=
      hl.prodMk_nhds (hl.comp hψ)
    have hb := (hq.continuousAt.tendsto.comp ha).eventually hH
    apply (hc'.tendsto.comp ha).congr'
    filter_upwards [hb] with n hn
    have he : H (query (a n, a (ψ n))) = jet (G (φ n)) (F (φ (ψ n)) x) :=
      hn.2 _ (hg (φ n)).toPreserves rfl
    rw [Function.comp_apply, combine, he]
    exact move_comp ((hg _).diff ((hf _).maps (hi hx))) ((hf _).diff (hi hx))
  have he : Tendsto (fun n => jet (G (φ n) ∘ F (φ n)) x) atTop (𝓝 (base x)) := by
    apply (tendsto_const_nhds (x := base x)).congr'
    refine Eventually.of_forall fun n => ?_
    have hd := (hinv (φ n)).eventuallyEq_of_mem (D.open_region.mem_nhds (hi hx))
    exact (Prod.ext (hinv (φ n) (hi hx)) (hd.fderiv_eq.trans fderiv_id)).symm
  have hz : base x = combine H (j, j) := tendsto_nhds_unique he (hr id tendsto_id)
  rw [hz]
  exact ⟨φ, hφ, hr (fun n => n + 1) (tendsto_add_atTop_nat 1)⟩

theorem uniform_patch {F : ℕ → VecField5} {x : Vec5}
    (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (e : Scale) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D.region ∧
      (∀ y ∈ U, y ∈ limitSet e F → ∃ X, ContDiffOn ℝ ∞ X U ∧
        ∀ z ∈ U, Rise e (fun n => jet (F n) z) (base z) (jet X z)) := by
  obtain ⟨H, hH⟩ := model D.regular hx (j := base x) hx
  obtain ⟨A, hA, R, hR, hsub⟩ := mem_nhds_prod_iff.mp hH
  obtain ⟨S, hS, V, hV, hinc⟩ := mem_nhds_prod_iff.mp hA
  let U := D.region ∩ interior S ∩ interior R ∩ base ⁻¹' interior V
  have hb : Continuous base := continuous_id.prodMk continuous_const
  have hu : IsOpen U := ((D.open_region.inter isOpen_interior).inter isOpen_interior).inter
    (isOpen_interior.preimage hb)
  have hp : x ∈ U := ⟨⟨⟨hx, mem_interior_iff_mem_nhds.mpr hS⟩,
    mem_interior_iff_mem_nhds.mpr hR⟩, mem_interior_iff_mem_nhds.mpr hV⟩
  refine ⟨U, hu, hp, fun _ hy => hy.1.1.1, fun y hy ⟨v, hv⟩ => ?_⟩
  let P := fun q : Frame × Vec5 => (H ((y, q.1), q.2)).1
  have hreg {j z} (hj : j ∈ interior V) (hz : z ∈ U) :=
    hsub (show ((y, j), z) ∈ A ×ˢ R from
      ⟨hinc ⟨interior_subset hy.1.1.2, interior_subset hj⟩, interior_subset hz.1.2⟩)
  have hP : ContDiffOn ℝ ∞ P (interior V ×ˢ U) := by
    intro q hq
    have hc : ContDiffAt ℝ ∞ (fun w : Frame × Vec5 => ((y, w.1), w.2)) q := by fun_prop
    exact (((hreg hq.1 hq.2).1.comp q hc).fst).contDiffWithinAt
  have he : EqOn (fun z => P (base y, z)) id U := by
    intro z hz
    have hh := (hreg hy.2 hz).2 id (identity_preserves _ _) (by simp [base, jet])
    exact congrArg Prod.fst hh
  have hd : ∀ᶠ n in atTop, EqOn (fun z => P (jet (F n) y, z)) (F n) U := by
    filter_upwards [hv.limit (isOpen_interior.mem_nhds hy.2)] with n hn z hz
    exact congrArg Prod.fst ((hreg hn hz).2 (F n) (hF n).toPreserves rfl)
  exact ⟨_, variation_on hu isOpen_interior hy.2 hP he hd hv⟩

theorem limit_cover (hν : 0 < ν) (hν1 : ν < 1) {F : ℕ → VecField5} {e : Scale} {x : Vec5}
    (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (hp : x ∈ limitSet e F) :
    D.region ⊆ limitSet e F := by
  let S := D.region ∩ limitSet e F
  have ho : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr (fun y hy => ?_)
    obtain ⟨U, hu, hyu, hU, hd⟩ := uniform_patch hF hy.1 e
    obtain ⟨X, _, hX⟩ := hd y hyu hy.2
    exact ⟨U, fun z hz => ⟨hU hz, _, hX z hz⟩, hu, hyu⟩
  have hc : closure S ∩ D.region ⊆ S := by
    intro y hy
    obtain ⟨U, hu, hyu, _, hd⟩ := uniform_patch hF hy.2 e
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hy.1 _ (hu.mem_nhds hyu)
    obtain ⟨X, _, hX⟩ := hd z hz hz'.2
    exact ⟨hy.2, _, hX y hyu⟩
  exact ((D.connected hν hν1).subset_of_closure_inter_subset ho ⟨x, hx, hx, hp⟩ hc).trans
    inter_subset_right

theorem variation (hν : 0 < ν) (hν1 : ν < 1) {F : ℕ → VecField5} {e : Scale} {x : Vec5}
    (hF : ∀ n, Central D (F n)) (hx : x ∈ D.region) (hp : x ∈ limitSet e F) :
    ∃ X, ContDiffOn ℝ ∞ X D.region ∧
      ∀ y ∈ D.region, Rise e (fun n => jet (F n) y) (base y) (jet X y) := by
  classical
  have hd := limit_cover hν hν1 hF hx hp
  let X : VecField5 := fun y => if hy : y ∈ D.region then (hd hy).choose.1 else 0
  have hl (y) (hy : y ∈ D.region) :
      ContDiffAt ℝ ∞ X y ∧ Rise e (fun n => jet (F n) y) (base y) (jet X y) := by
    obtain ⟨U, hu, hyu, hU, ha⟩ := uniform_patch hF hy e
    obtain ⟨Y, hm, hY⟩ := ha y hyu (hd hy)
    have he : EqOn X Y U := by
      intro z hz
      dsimp only [X]
      rw [dite_eq_left (hU hz)]
      exact congrArg Prod.fst ((hd (hU hz)).choose_spec.unique (hY z hz))
    have he' := he.eventuallyEq_of_mem (hu.mem_nhds hyu)
    refine ⟨(hm.contDiffAt (hu.mem_nhds hyu)).congr_of_eventuallyEq he', ?_⟩
    rw [jet, he'.fderiv_eq, he hyu]
    exact hY y hyu
  exact ⟨X, fun y hy => (hl y hy).1.contDiffWithinAt, fun y hy => (hl y hy).2⟩

structure Infinitesimal (D : tTube ν) (X : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ X D.region
  tangent : ∀ x ∈ D.region, fderiv ℝ D.param x (X x) = 0
  natural : ∀ G, Motion D G → ∀ x ∈ D.region, fderiv ℝ G x (X x) = X (G x)
  killing : ∀ x ∈ D.region, ∀ i j, lieDerivMetric5 X D.auxiliary x i j = 0
  exterior : ∀ x ∈ D.region, 0 < D.param x → ∀ i j, lieDerivMetric5 X D.physical x i j = 0

theorem infinitesimal {F : ℕ → VecField5} {X : VecField5} {e : Scale}
    (hF : ∀ n, Central D (F n)) (hX : ContDiffOn ℝ ∞ X D.region)
    (hj : ∀ x ∈ D.region, Rise e (fun n => jet (F n) x) (base x) (jet X x)) :
    Infinitesimal D X := by
  have hd (y) (hy : y ∈ D.region) :=
    (hX.contDiffAt (D.open_region.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply ((hj y hy).fst.comp (D.diff_param hy).hasFDerivAt).unique
    exact (Rise.constant e (D.param y)).congr (Eventually.of_forall fun n =>
      ((hF n).param _ hy).symm)
  · intro G hg y hy
    apply ((hj y hy).fst.comp (hg.diff hy).hasFDerivAt).unique
    exact (hj _ (hg.maps hy)).fst.congr (Eventually.of_forall fun n =>
      (hF n).all G hg y hy)
  · intro y hy
    exact MyersPerryRigidity.Returns.Rise.killing D.regular hy (hd y hy) (hj y hy)
      (fun n => (hF n).metric y hy)
  · intro y hy hp
    exact MyersPerryRigidity.Returns.Rise.killing D.regular_phys hy (hd y hy) (hj y hy)
      (fun n => (hF n).isometry y hy hp)

namespace Infinitesimal
variable {X : VecField5}

theorem stationary (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t)) :
    stationaryOn X D.region := by
  intro y hy s
  rw [← d.natural _ (ht s) y hy, translate_rate]
  rfl

theorem conserved (d : Infinitesimal D X) : Conserved D.region X D.param :=
  ⟨fun _ hx => D.diff_param hx, d.tangent⟩

theorem complete (hν : 0 < ν) (hν1 : ν < 1) (d : Infinitesimal D X)
    (ht : ∀ t, Motion D (translate t)) :
    Solves X D.region (run X D.region) :=
  d.conserved.complete ⟨D.open_region, d.smooth⟩ D.stable (d.stationary ht)
    (fun _ hx => D.compact_level hν hν1 (D.valid hx))

theorem direction_of_tangent (hν : 0 < ν) (hν1 : ν < 1) (d : Infinitesimal D X)
    (ht : ∀ t, Motion D (translate t)) (hv : ∀ t, Motion D (D.orbit t)) :
    direction D X := by
  let F := run X D.region
  have h : Solves X D.region F := d.complete hν hν1 ht
  have he (s) (y) (hy : y ∈ D.region) : D.param (F s y) = D.param y :=
    d.conserved.on_orbit h hy s
  have hc (s) (G) (hg : Motion D G) : commute D (F s) G := by
    intro y hy
    apply h.agree (f := fun t => G (F t y)) (hg.maps hy) _ (by rw [h.initial _ hy])
    intro t _
    have hm := h.maps t hy
    exact ⟨((hg.diff hm).hasFDerivAt.comp_hasDerivAt t (h.ode y hy t)).congr_deriv
      (d.natural _ hg _ hm), hg.maps hm⟩
  refine ⟨F, h, fun s => ⟨⟨⟨h.joint.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨mem_univ s, hy⟩), h.maps s, ?_⟩, he s, ?_, fun t => hc s _ (ht t),
      fun t => hc s _ (hv t)⟩, hc s⟩⟩
  · intro y hy
    exact h.isometry D.regular hy (fun t => d.killing _ (h.maps t hy)) s
  · intro y hy hp
    exact h.isometry D.regular_phys hy
      (fun t => d.exterior _ (h.maps t hy) (hp.trans_eq (he _ _ hy).symm)) s

end Infinitesimal

theorem correction {p : D.region} {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (σ : Q →ₗ[ℝ] fields D) (P : Frame →L[ℝ] Q)
    (hp : ∀ w, P (jet (σ w).val p) = w) :
    ∃ g : Frame → Q, Tendsto g (𝓝 (base p)) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 (base p), P (move (expMap σ (g y)) y - base p) = 0 := by
  let f := fun q : Q × Frame => P (move (expMap σ q.1) q.2 - base p)
  apply correct_parameter f
  · have ho : IsOpen ((univ : Set Q) ×ˢ frames D) :=
      isOpen_univ.prod (D.open_region.preimage continuous_fst)
    have hc := (smooth_move σ).contDiffAt (ho.mem_nhds
      (show ((0 : Q), base p) ∈ univ ×ˢ frames D from ⟨mem_univ _, p.property⟩))
    exact P.contDiff.contDiffAt.comp _ (hc.sub contDiffAt_const)
  · simp only [f, move_zero σ p.property, sub_self, map_zero]
  · intro w
    have h := (line_rate σ p.property w).sub_const (base p)
    have he := P.hasFDerivAt.comp_hasDerivAt 0 h
    rw [hp] at he
    exact he

theorem limit_mem (hν : 0 < ν) (hν1 : ν < 1) {p : D.region}
    (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    {e : Scale} {F : ℕ → VecField5} {v : Frame} (hF : ∀ n, Central D (F n))
    (hr : Rise e (fun n => jet (F n) p) (base p) v) : v ∈ W D p := by
  obtain ⟨X, hX, hj⟩ := variation hν hν1 hF p.property (e := e) ⟨_, hr⟩
  rw [hr.unique (hj _ p.property)]
  exact jet_mem D p ((infinitesimal hF hX hj).direction_of_tangent hν hν1 ht ho)

theorem detect (hν : 0 < ν) (hν1 : ν < 1) {p : D.region}
    (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    (P : Frame →L[ℝ] W D p) (hP : ∀ w : W D p, P w = w) :
    ∀ᶠ j in 𝓝 (base p), ∀ G, Central D G → jet G p = j → P (j - base p) = 0 → j = base p := by
  by_contra h
  let S := {j | ∃ G, Central D G ∧ jet G p = j ∧ P (j - base p) = 0 ∧ j ≠ base p}
  have he : base p ∈ closure S := by
    refine mem_closure_iff_nhds.mpr (fun U hu => ?_)
    by_contra hem
    apply h
    filter_upwards [hu] with j hj G hG h₁ h₂
    exact by_contra fun h₃ => hem ⟨j, hj, G, hG, h₁, h₂, h₃⟩
  obtain ⟨j, hj, hb⟩ := mem_closure_iff_seq_limit.mp he
  choose F hF heq hzero hn using (show ∀ n, ∃ G, Central D G ∧ jet G p = j n ∧
    P (j n - base p) = 0 ∧ j n ≠ base p from hj)
  obtain ⟨φ, e, v, hv, hr⟩ := MyersPerryRigidity.Returns.normalize hb hn
  have hm : v ∈ W D p := limit_mem hν hν1 ht ho (fun n => hF (φ n)) (hr.congr
    (Eventually.of_forall fun n => (heq (φ n)).symm))
  have hz : P v = 0 := by
    have h₀ := (P.continuous.tendsto v).comp hr
    apply tendsto_nhds_unique h₀
    simpa only [Function.comp_def, map_smul, hzero, smul_zero] using
      (tendsto_const_nhds (α := ℕ) (f := atTop) (x := (0 : W D p)))
  have hz' : (⟨v, hm⟩ : W D p) = 0 := (hP ⟨v, hm⟩).symm.trans hz
  exact hv (congrArg Subtype.val hz')

theorem cancel (hν : 0 < ν) (hν1 : ν < 1) {p : D.region}
    (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    (σ : W D p →ₗ[ℝ] fields D) (hs : ∀ w, jet (σ w).val p = w.val) :
    ∃ g : Frame → W D p, Tendsto g (𝓝 (base p)) (𝓝 0) ∧
      ∀ᶠ j in 𝓝 (base p), ∀ F, Central D F → jet F p = j →
        EqOn (expMap σ (g j) ∘ F) id D.region := by
  obtain ⟨P, hP⟩ := projection_exists D p
  obtain ⟨g, hg, he⟩ := correction (p := p) (Q := W D p) σ P (fun w => by rw [hs, hP])
  have hm : Tendsto (fun j => move (expMap σ (g j)) j) (𝓝 (base p)) (𝓝 (base p)) := by
    have hu : IsOpen (univ ×ˢ frames D : Set (W D p × Frame)) :=
      isOpen_univ.prod (D.open_region.preimage continuous_fst)
    have hc := (smooth_move (Q := W D p) σ).continuousOn.continuousAt
      (hu.mem_nhds (show ((0 : W D p), base p) ∈ univ ×ˢ frames D from ⟨mem_univ _, p.property⟩))
    have hd := hc.tendsto.comp (hg.prodMk_nhds tendsto_id)
    simpa only [Function.comp_def, id, move_zero (Q := W D p) σ p.property] using hd
  refine ⟨g, hg, ?_⟩
  filter_upwards [he, hm.eventually (detect hν hν1 ht ho P hP)] with j hj hd F hF hfj
  have ha : Central D (expMap σ (g j)) := (family_generates (Q := W D p) σ (g j)).2 1
  have hc := ha.comp hF
  have hb : jet (expMap σ (g j) ∘ F) p = move (expMap σ (g j)) j := by
    rw [← move_comp (ha.toMotion.diff (hF.maps p.property)) (hF.toMotion.diff p.property), hfj]
  have hfix := hb.trans (hd _ hc hb hj)
  have hf : p.val ∈ fixedJets (expMap σ (g j) ∘ F) :=
    ⟨congrArg Prod.fst hfix, congrArg Prod.snd hfix⟩
  exact fun _ hy => (hc.toPreserves.propagate D.regular (D.connected hν hν1) (Subset.refl _)
    ⟨_, p.property, hf⟩ hy).1

theorem recurrent_flows (hν : 0 < ν) (hν1 : ν < 1) {V : VecField5} {i : I}
    (ht : generates D timeField translate) (ho : generates D V D.orbit)
    (p : D.region) (hi : i ≠ 0) :
    ∃ (Y : ℕ → VecField5) (Ψ : ℕ → ℝ → VecField5), (∀ n, generates D (Y n) (Ψ n)) ∧
      (∀ n, |V p i| ≤ |Y n p i|) ∧
      Tendsto (fun n => jet (Ψ n 1) p) atTop (𝓝 (base p)) := by
  let a (n : ℕ) := -(D.orbit n p 0)
  let Z (n : ℕ) := (a n) • timeField + (n : ℝ) • V
  let Φ (n : ℕ) (s : ℝ) := translate (s * a n) ∘ D.orbit (s * n)
  have h (n) : generates D (Z n) (Φ n) := (ht.scale _).add (ho.scale _)
  obtain ⟨K, hk, hU, hK⟩ := D.compact_level hν hν1 (D.valid p.property)
  have h₁ (n) : Φ n 1 p ∈ insert p.val K := by
    apply mem_insert_of_mem
    simp only [Φ, Function.comp_apply, one_mul]
    exact hK _ ((ho.2 _).maps p.property) ((ho.2 _).param _ p.property)
  have h₂ (n) : EqOn (Φ n (-1) ∘ Φ n 1) id D.region := by
    intro x hx
    rw [Function.comp_apply, ← (h n).1.add _ _ hx, neg_add_cancel, (h n).1.initial _ hx]
    rfl
  obtain ⟨φ, hφ, hl⟩ := recurrence (hk.insert _) (insert_subset p.property hU)
    (mem_insert p.val K) (fun n => ((h n).2 1).toMotion)
    (fun n => ((h n).2 (-1)).toMotion) h₁ h₂
  refine ⟨fun n => (-1 : ℝ) • Z (φ n) + Z (φ (n + 1)),
    fun n s => Φ (φ n) (s * (-1)) ∘ Φ (φ (n + 1)) s,
    fun n => ((h _).scale _).add (h _), ?_, by simpa only [one_mul] using hl⟩
  intro n
  have hφ' : 1 ≤ (φ (n + 1) : ℝ) - (φ n : ℝ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hφ (Nat.lt_succ_self n)
  have hz : timeField p i = 0 := by simp [timeField, basisVec5, hi]
  simp only [Z, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    hz, smul_eq_mul, mul_zero, zero_add, neg_one_mul, neg_add_eq_sub, ← sub_mul, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (hφ'.trans (le_abs_self _))

theorem periodic_flow (hν : 0 < ν) (hν1 : ν < 1) {V : VecField5} {i : I}
    (ht : generates D timeField translate) (ho : generates D V D.orbit)
    (p : D.region) (hi : i ≠ 0) (hp : V p i ≠ 0) :
    ∃ X Φ, generates D X Φ ∧ EqOn (Φ 1) id D.region ∧ X p i ≠ 0 := by
  obtain ⟨Y, Ψ, hY, hb, hl⟩ := recurrent_flows hν hν1 ht ho p hi
  obtain ⟨σ, hs⟩ := section_exists D p
  obtain ⟨g, hg, hc⟩ := cancel hν hν1 (fun s => (ht.2 s).toMotion) (fun s => (ho.2 s).toMotion) σ hs
  let j (n : ℕ) := jet (Ψ n 1) p
  have hu : Continuous (fun w : W D p => w.val.1 i) :=
    (proj5CLM i).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have ha : Tendsto (fun n => (σ (g (j n))).val p i) atTop (𝓝 0) := by
    have hv : (fun n => (σ (g (j n))).val p i) = (fun w : W D p => w.val.1 i) ∘ g ∘ j :=
      funext fun n => congrArg (fun z : Frame => z.1 i) (hs _)
    rw [hv]
    exact (hu.tendsto 0).comp (hg.comp hl)
  obtain ⟨n, he, hs'⟩ := ((hl.eventually hc).and (ha.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < |V p i| by simpa using abs_pos.mpr hp)))).exists
  have h₁ := family_generates (Q := W D p) σ (g (j n))
  refine ⟨_, _, h₁.add (hY n), he _ ((hY n).2 1) rfl, ?_⟩
  intro hz
  have hh : |(σ (g (j n))).val p i| < |V p i| := hs'
  change (σ (g (j n))).val p i + Y n p i = 0 at hz
  rw [eq_neg_of_add_eq_zero_left hz, abs_neg] at hh
  exact hh.not_ge (hb n)

section TubeGenerators
variable {g : MetricField} {U : Set E} {δ : ℝ} {V : VecField5}

def tubeOf (hν : 0 < ν) (hν1 : ν < 1) (T : tHorizonTube ν (g ∘ coords) V δ)
    (h : StationaryVacuum ν g U)
    (hi : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ coords ⁻¹' U) : tTube ν :=
  ⟨T.totSignedTube, g ∘ coords, T.productMetric, T.product_patch hν hν1 h,
    h.patch T.open_region (T.inside.trans hi),
    fun _ hx => T.positive_product hν hν1 h hx, T.flow⟩

theorem time_central (hν : 0 < ν) (hν1 : ν < 1) (T : tHorizonTube ν (g ∘ coords) V δ)
    (h : StationaryVacuum ν g U)
    (hi : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ coords ⁻¹' U) :
    generates (tubeOf hν hν1 T h hi) timeField translate := by
  have ha (s t : ℝ) (x : Vec5) :
      translate s (translate t x) = translate t (translate s x) := add_right_comm _ _ _
  refine ⟨⟨T.open_region, contDiffOn_const, T.stable, ?_, ?_⟩, fun s => ⟨⟨T.product_time h s,
    fun _ hx => T.time_param hx _, ?_, fun t x _ => ha s t x, ?_⟩, ?_⟩⟩
  · intro x _; simp [translate]
  · intro x _ t
    have hd := (hasDerivAt_id' t).smul_const (basisVec5 0)
    rw [one_smul] at hd
    exact hd.const_add x
  · intro x hx _ u v
    change bilinForm5 (g (coords (translate s x))) _ _ = bilinForm5 (g (coords x)) u v
    rw [translate_rate, show coords (translate s x) = shift s (coords x) from MyersPerryRigidity.coords_translate s x, h.stationary _ _ (hi (T.inside hx))]
    rfl
  · exact fun t x hx => (T.commutes t s x hx).symm
  · exact fun G hG x hx => (hG.time s _ hx).symm

theorem orbit_central (hν : 0 < ν) (hν1 : ν < 1) (T : tHorizonTube ν (g ∘ coords) V δ)
    (h : StationaryVacuum ν g U)
    (hi : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ coords ⁻¹' U)
    (hs : ContDiffOn ℝ ∞ V (ToroidalSweep.band ν (1 - δ) (1 + δ))) :
    generates (tubeOf hν hν1 T h hi) V T.flow := by
  refine ⟨⟨T.open_region, hs.mono T.inside, T.stays, T.flow_zero, T.generates⟩, fun s =>
    ⟨⟨T.product_flow s, fun _ hx => T.param_flow s hx, ?_, T.commutes s, ?_⟩, ?_⟩⟩
  · exact fun x hx hp => T.isometry s x hx ((T.side hx).mpr hp).le
  · intro t x hx
    change T.flow s (T.flow t x) = T.flow t (T.flow s x)
    rw [← T.flow_add s t x hx, ← T.flow_add t s x hx, add_comm]
  · exact fun G hG x hx => (hG.along s _ hx).symm

theorem spatial_velocity (T : tHorizonTube ν (g ∘ coords) V δ)
    {p : Vec5} (hp : p ∈ tHorizon ν) (hs : 0 < (g ∘ coords) p 0 0) :
    ∃ i : I, i ≠ 0 ∧ V p i ≠ 0 := by
  by_contra! he
  have hv : V p = (V p 0) • basisVec5 0 := by
    ext i
    by_cases hi : i = 0
    · simp [hi, basisVec5]
    · simp [basisVec5, he i hi, hi]
  have hz := T.normal p hp (V p) (T.tangent p hp)
  have hb : bilinForm5 ((g ∘ coords) p) (basisVec5 0) (V p 0 • basisVec5 0) =
      V p 0 * (g ∘ coords) p 0 0 := by simp [bilinForm5, basisVec5, mul_comm]
  rw [hv, bilinForm5_smul_left, hb] at hz
  exact (mul_pos (T.time_pos _ hp) (mul_pos (T.time_pos _ hp) hs)).ne' hz

end TubeGenerators

namespace generates
variable {X : VecField5} {Φ : ℝ → VecField5} (d : generates D X Φ)
include d

theorem stationary (ht : generates D timeField translate) : stationaryOn X D.region := by
  intro x hx t
  rw [← d.natural (ht.2 t).toMotion hx, translate_rate]
  rfl

theorem killing (x : Vec5) (hx : x ∈ D.region) (hp : 1 < RingOptics.level ν x) (i j : I) :
    lieDerivMetric5 X D.physical x i j = 0 := by
  have hr (u v : Vec5) := d.1.rate D.regular_phys hx 0 u v
  have h := hr (basisVec5 i) (basisVec5 j)
  have hd : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ Vec5 := (d.1.variational hx 0).1
  have hk (s : ℝ) := (d.2 s).isometry _ hx ((D.side hx).mp hp)
  simp only [hd, d.1.initial _ hx, ContinuousLinearMap.id_apply, hk] at h
  simpa [basisVec5, Pi.single_apply] using h.unique (hasDerivAt_const _ _)

theorem nontrivial (hν : 0 < ν) (hν1 : ν < 1) {p : Vec5} (hp : p ∈ tHorizon ν)
    {i : I} (hi : X p i ≠ 0) {W : Set Vec5} (hw : W ⊆ D.region)
    (hc : ∃ r : ℝ, 0 < r ∧ ToroidalSweep.band ν 1 (1 + r) ⊆ W) :
    ∃ t, ∃ x ∈ W, Φ t x ≠ x := by
  obtain ⟨r, hr, hb⟩ := hc
  have hinv : 1 < ν⁻¹ := one_lt_inv hν hν1
  have hp_dom : p ∈ RingOptics.domain ν := RingOptics.horizon_mem hν hν1 hp
  have hv1 : validLevel ν 1 := ⟨zero_lt_one, by linarith⟩
  have hpair : ContDiffAt ℝ ∞ (fun s : ℝ => (s, p)) 1 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hcd : ContDiffAt ℝ ∞ ((fun z : ℝ × Vec5 => RingOptics.project ν z.1 z.2) ∘
      fun s : ℝ => (s, p)) 1 := (RingOptics.joint_cd hν hv1 hp_dom).comp 1 hpair
  have hp1 : RingOptics.project ν 1 p = p := by
    simpa only [show RingOptics.level ν p = 1 from hp] using RingOptics.project_identity hν hp_dom
  have hcont : ContinuousAt (fun s : ℝ => RingOptics.project ν s p) 1 := hcd.continuousAt
  have ht : Tendsto (fun s : ℝ => RingOptics.project ν s p) (𝓝[>] 1) (𝓝 p) := by
    simpa only [hp1] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 1) hcont.tendsto
  have he := (d.1.smooth.continuousOn.continuousAt
    (D.open_region.mem_nhds (D.contains hp))).eventually_ne
      (show X p ≠ 0 from fun h => hi (by rw [h]; rfl))
  let r' := min r ((ν⁻¹ - 1) / 2)
  have hr' : 0 < r' := lt_min hr (by linarith)
  have hs : Ioo 1 (1 + r') ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hr')
  obtain ⟨s, hx, h₀⟩ := ((ht.eventually he).and (eventually_mem_set.mpr hs)).exists
  have hvs : validLevel ν s := ⟨zero_lt_one.trans h₀.1, by
    have hsinv : s < ν⁻¹ := by
      have : r' ≤ (ν⁻¹ - 1) / 2 := min_le_right _ _
      linarith [h₀.2]
    exact (mul_inv_cancel₀ hν.ne') ▸ mul_lt_mul_of_pos_left hsinv hν⟩
  have hl : RingOptics.level ν (RingOptics.project ν s p) = s :=
    RingOptics.project_level hν hvs hp_dom
  have hm : RingOptics.project ν s p ∈ W := hb ⟨by
    change 1 < RingOptics.level ν (RingOptics.project ν s p)
    linarith [hl, h₀.1], by
    change RingOptics.level ν (RingOptics.project ν s p) < 1 + r
    have : r' ≤ r := min_le_left _ _
    linarith [hl, h₀.2]⟩
  by_contra! h
  have heq : (fun t => Φ t (RingOptics.project ν s p)) = (fun _ => RingOptics.project ν s p) :=
    funext fun t => h t _ hm
  have hd := d.1.ode _ (hw hm) 0
  rw [heq, d.1.initial _ (hw hm)] at hd
  exact hx (hd.unique (hasDerivAt_const _ _))

end generates
end tReturns
end FamilyAndDetection

section GlobalAssembly

private theorem scale_killing {m : Sym2Field5} {S : Set Vec5} {Z : VecField5}
    (hk : IsKillingField5 Z m S) (a : ℝ) :
    IsKillingField5 (fun x => a • Z x) m S := by
  intro x hx i j
  have hd (k l : I) : pderiv5 k (fun z => (a • Z z) l) x =
      a * pderiv5 k (fun z => Z z l) x := by
    change fderiv ℝ (a • (fun z => Z z l)) x (basisVec5 k) = _
    rw [fderiv_const_smul_field]
    rfl
  calc
    _ = a * lieDerivMetric5 Z m x i j := by
      simp only [lieDerivMetric5, hd, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl (fun k _ => mul_assoc a (Z x k) _)
        · exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ a _)
      · exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ a _)
    _ = 0 := by rw [hk x hx, mul_zero]

private theorem restrict_tPeriod {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {D : tTube ν} {X : VecField5} {Φ : ℝ → VecField5}
    (d : tReturns.generates D X Φ) (ht : tReturns.generates D timeField translate)
    (h1 : EqOn (Φ 1) id D.region) {p : Vec5} (hp : p ∈ tHorizon ν) {i : I} (hi : X p i ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ 1 + η < ν⁻¹ ∧
      ∃ Y : VecField5, StationaryKilling D.physical (ToroidalSweep.band ν 1 (1 + η)) Y ∧
        ∃ P : PeriodicExteriorSeed ν Y, P.region ⊆ ToroidalSweep.band ν 1 (1 + η) := by
  have hinv : 1 < ν⁻¹ := one_lt_inv hν hν1
  obtain ⟨η₀, hη₀, he₀⟩ := D.covers_part hν hν1 D.pos
  let η := min η₀ ((ν⁻¹ - 1) / 2)
  have hη : 0 < η := lt_min hη₀ (by linarith)
  have hηu : 1 + η < ν⁻¹ := by
    have : η ≤ (ν⁻¹ - 1) / 2 := min_le_right _ _
    linarith
  have he : ToroidalSweep.band ν (1 - η) (1 + η) ⊆ D.part D.width := by
    have hle : η ≤ η₀ := min_le_left _ _
    exact fun _ hx => he₀ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : ToroidalSweep.band ν (1 - η) (1 + η) ⊆ D.region := fun _ hx => (he hx).1
  obtain ⟨a, ha, _, hA⟩ := D.inside_band hν hν1 hη
  let W := D.part a ∩ {x | 1 < RingOptics.level ν x}
  have ho : IsOpen W := (D.open_part a).inter
    (isOpen_lt continuous_const ((continuous_rho hν).comp coords.continuous))
  have hW : W ⊆ D.region := fun _ hx => hx.1.1
  have hsub : W ⊆ ToroidalSweep.band ν 1 (1 + η) := fun _ hx => ⟨hx.2, (hA hx.1).2⟩
  obtain ⟨r, hr, hr'⟩ := D.covers_part hν hν1 ha
  have hc : ∃ r, 0 < r ∧ ToroidalSweep.band ν 1 (1 + r) ⊆ W :=
    ⟨r, hr, fun _ hx => ⟨hr' ⟨(sub_lt_self _ hr).trans hx.1, hx.2⟩, hx.1⟩⟩
  have hz : ∀ x ∈ W, Φ 0 x = x := fun _ hx => d.1.initial _ (hW hx)
  have hadd : ∀ s t, ∀ x ∈ W, Φ (s + t) x = Φ s (Φ t x) := fun s t _ hx => d.1.add _ _ (hW hx)
  have hmaps : ∀ s, MapsTo (Φ s) W W := by
    intro s x hx
    have hy := d.1.maps s (hW hx)
    have heq := (d.2 s).param x (hW hx)
    refine ⟨⟨hy, ?_⟩, (D.side hy).mpr ?_⟩
    · rw [heq]; exact hx.1.2
    · rw [heq]; exact (D.side (hW hx)).mp hx.2
  have hode : ∀ x ∈ W, ∀ t, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t :=
    fun _ hx => d.1.ode _ (hW hx)
  have hper : ∀ x ∈ W, Φ 1 x = x := fun _ hx => h1 (hW hx)
  have hne : ∃ t, ∃ x ∈ W, Φ t x ≠ x := d.nontrivial hν hν1 hp hi hW hc
  obtain ⟨c, _, hker⟩ := MyersPerryRigidity.Lift.normalize hz hadd
    (fun x hx => continuous_iff_continuousAt.mpr fun t => (hode x hx t).continuousAt) hper hne
  have hsub_ext : ToroidalSweep.band ν 1 (1 + η) ⊆ ToroidalSweep.band ν (1 - η) (1 + η) :=
    fun _ hx => ⟨(sub_lt_self _ hη).trans hx.1, hx.2⟩
  have hkX : IsKillingField5 X D.physical (ToroidalSweep.band ν 1 (1 + η)) :=
    fun x hx => d.killing x (hb (hsub_ext hx)) hx.1
  let Y : VecField5 := fun x => c • X x
  have hY : StationaryKilling D.physical (ToroidalSweep.band ν 1 (1 + η)) Y :=
    ⟨(d.1.smooth.mono (hb.trans Subset.rfl)).mono hsub_ext |>.const_smul c,
      fun x hx t => congrArg (c • ·) ((d.stationary ht) x (hb (hsub_ext hx)) t),
      scale_killing hkX c⟩
  refine ⟨η, hη, hηu, Y, hY, ⟨W, ho, fun _ hx => (hsub hx).1, hc,
    fun s => Φ (c * s), ?_, fun t => hmaps _, ?_, hker⟩, hsub⟩
  · simpa only [mul_zero] using hz
  · intro x hx t
    have hmul : HasDerivAt (fun s => c * s) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    exact (hode x hx (c * t)).scomp t hmul

/-- Construct an exterior periodic Killing collar seed from any toroidal horizon tube
at a point with positive stationary lapse `(g ∘ coords) p 0 0 > 0`. -/
theorem tPeriodic_seed {ν δ : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hs : ∃ p ∈ tHorizon ν, 0 < (g ∘ coords) p 0 0)
    (hu : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ coords ⁻¹' U)
    {V : VecField5} (hV : ContDiffOn ℝ ∞ V (ToroidalSweep.band ν (1 - δ) (1 + δ)))
    (T : tHorizonTube ν (g ∘ coords) V δ) :
    ∃ η : ℝ, 0 < η ∧ 1 + η < ν⁻¹ ∧
      ∃ Y : VecField5, StationaryKilling (g ∘ coords) (ToroidalSweep.band ν 1 (1 + η)) Y ∧
        ∃ P : PeriodicExteriorSeed ν Y, P.region ⊆ ToroidalSweep.band ν 1 (1 + η) := by
  obtain ⟨p, hp, hsp⟩ := hs
  obtain ⟨i, hi, hv⟩ := tReturns.spatial_velocity T hp hsp
  have ht := tReturns.time_central hν hν1 T h hu
  have ho := tReturns.orbit_central hν hν1 T h hu hV
  obtain ⟨X, Φ, hd, h1, hne⟩ :=
    tReturns.periodic_flow hν hν1 ht ho ⟨p, T.contains hp⟩ hi hv
  exact restrict_tPeriod hν hν1 hd ht h1 hp hne

private def periodicSeed_transfer {ν : ℝ} {Y W : VecField5}
    (P : PeriodicExteriorSeed ν Y) (hWY : EqOn W Y P.region) :
    PeriodicExteriorSeed ν W where
  region := P.region
  open_region := P.open_region
  inside := P.inside
  covers := P.covers
  flow := P.flow
  flow_zero := P.flow_zero
  invariant := P.invariant
  generates := fun x hx t => by
    have hd := P.generates x hx t
    rwa [← hWY (P.invariant t hx)] at hd
  kernel := P.kernel

private theorem band_top_eq_axisFree {ν : ℝ} (hν : 0 < ν) :
    ToroidalSweep.band ν 1 (ν⁻¹) = axisFreeExterior ν :=
  Set.ext fun x => and_congr_right fun _ => rho_lt_inv_iff hν (coords x)

/-- Smooth stationary Hawking rigidity near every centrifugally balanced
five-dimensional Emparan–Reall `S¹ × S²` black-ring exterior (`0 < ν < 1`). -/
theorem black_ring_smooth_rigidity : Claim.smoothRigidity := by
  intro ν hν hν1
  obtain ⟨ε, hε_pos, hε_le, hunif⟩ := toroidal_uniform_geometry hν hν1
  refine ⟨ε, hε_pos, fun g U h hc => ?_⟩
  obtain ⟨hi, _, hergo, hstrict⟩ := hunif g U h hc
  have hex : ToroidalSweep.canExtend ν (g ∘ coords) := toroidal_canExtend hν h hstrict
  obtain ⟨δ, _, _, _, hu, V, hV_cd, _, _, ⟨T⟩, _⟩ := exists_tHorizonTube hν hν1 h hi
  obtain ⟨η, hη, hηu, Y, hY, P₀, hP₀⟩ := tPeriodic_seed hν hν1 h hergo hu hV_cd T
  obtain ⟨Z, hZ, hZY⟩ :=
    ToroidalSweep.global_field hν (lt_add_of_pos_right 1 hη) hηu hY hex
  rw [band_top_eq_axisFree hν] at hZ
  obtain ⟨W, hW, hWZ⟩ := stationaryKilling_extend_axis hν hν1 h hZ
  have hsub_top : ToroidalSweep.band ν 1 (1 + η) ⊆ axisFreeExterior ν := by
    rw [← band_top_eq_axisFree hν]
    exact fun _ hx => ⟨hx.1, hx.2.trans hηu⟩
  have hWY : EqOn W Y P₀.region := fun x hx =>
    (hWZ (hsub_top (hP₀ hx))).trans (hZY (hP₀ hx))
  exact rotation_of_periodic_seed hν hν1 h hc hε_le hW (periodicSeed_transfer P₀ hWY)

end GlobalAssembly

end TruthMines.Results.BlackRingRigidity.RingPeriodicSeed
