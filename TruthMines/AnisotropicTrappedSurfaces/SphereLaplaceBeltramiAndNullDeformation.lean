module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Intrinsic Laplace–Beltrami Geometry on `S²` and Global Elliptic Comparison

This module constructs the intrinsic differential operators `∇_{S²}` and `Δ_{S²}` on the
canonical unit 2-sphere `UnitSphere2` (`S² ⊂ ℝ³`) via degree-0 homogeneous extensions on
`ℝ³ \ {0}`, avoiding coordinate singularities at the poles, and proves the global second-order
maximum principle and semilinear Liouville comparison theorems even when the shear-energy
weight `M₀ ≥ 0` vanishes outside small geodesic caps.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

open scoped BigOperators

/-- Concrete 3-dimensional ambient Euclidean space `ℝ³`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Euclidean inner product on `ℝ³`. -/
def dot3 (x y : Vec3) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (x : Vec3) : ℝ :=
  dot3 x x

/-- Euclidean norm on `ℝ³`. -/
noncomputable def norm3 (x : Vec3) : ℝ :=
  Real.sqrt (normSq3 x)

/-- The canonical unit 2-sphere `S² = { ω ∈ ℝ³ : |ω|² = 1 }`. -/
abbrev UnitSphere2 : Type :=
  { ω : Vec3 // normSq3 ω = 1 }

/-- North pole `(0, 0, 1) ∈ S²`. -/
def northPole2 : UnitSphere2 :=
  ⟨![0, 0, 1], by simp [normSq3, dot3]⟩

instance : Nonempty UnitSphere2 :=
  ⟨northPole2⟩

/-- Antipodal map `ω ↦ -ω` on `S²`. -/
def antipode2 (p : UnitSphere2) : UnitSphere2 :=
  ⟨-p.1, by
    have hp := p.2
    simp only [normSq3, dot3, Pi.neg_apply] at hp ⊢
    linarith⟩

lemma dot3_comm (x y : Vec3) : dot3 x y = dot3 y x := by
  simp only [dot3]; ring

lemma normSq3_nonneg (x : Vec3) : 0 ≤ normSq3 x := by
  simp only [normSq3, dot3]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma normSq3_eq_zero_iff (x : Vec3) : normSq3 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    simp only [normSq3, dot3] at h
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · rintro rfl
    simp [normSq3, dot3]

lemma normSq3_pos_of_ne_zero {x : Vec3} (hx : x ≠ 0) : 0 < normSq3 x :=
  lt_of_le_of_ne (normSq3_nonneg x) (Ne.symm ((normSq3_eq_zero_iff x).not.mpr hx))

lemma norm3_pos_of_ne_zero {x : Vec3} (hx : x ≠ 0) : 0 < norm3 x :=
  Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hx)

lemma normSq3_smul (c : ℝ) (x : Vec3) : normSq3 (c • x) = c ^ 2 * normSq3 x := by
  simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul]
  ring

/-- Project any nonzero vector `x ∈ ℝ³ \ {0}` radially onto `S²`. -/
noncomputable def projSphere2 (x : Vec3) (hx : x ≠ 0) : UnitSphere2 :=
  ⟨(norm3 x)⁻¹ • x, by
    rw [normSq3_smul]
    have hpos : 0 < normSq3 x := normSq3_pos_of_ne_zero hx
    have hsq : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt (le_of_lt hpos)
    have hne : norm3 x ≠ 0 := ne_of_gt (norm3_pos_of_ne_zero hx)
    field_simp [hne]
    linarith⟩

lemma unit_coe_ne_zero (ω : UnitSphere2) : ω.1 ≠ 0 := by
  intro h
  have h1 := ω.2
  rw [h] at h1
  simp [normSq3, dot3] at h1

lemma projSphere2_coe_unit (ω : UnitSphere2) :
    projSphere2 ω.1 (unit_coe_ne_zero ω) = ω := by
  apply Subtype.ext
  funext i
  simp [projSphere2, norm3, ω.2]

lemma cauchy_schwarz_dot3 (x y : Vec3) :
    (dot3 x y) ^ 2 ≤ normSq3 x * normSq3 y := by
  simp only [normSq3, dot3]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

lemma dot3_unit_mem_Icc (p ω : UnitSphere2) : dot3 p.1 ω.1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcs := cauchy_schwarz_dot3 p.1 ω.1
  rw [p.2, ω.2, mul_one] at hcs
  exact ⟨by nlinarith, by nlinarith⟩

/-- Compactness of the unit 2-sphere `S² ⊂ ℝ³`. -/
instance unitSphere2_compactSpace : CompactSpace UnitSphere2 := by
  have hclosed : IsClosed { x : Vec3 | normSq3 x = 1 } := by
    have hcont : Continuous normSq3 := by
      unfold normSq3 dot3
      continuity
    exact isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded { x : Vec3 | normSq3 x = 1 } := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsum : normSq3 x = 1 := hx
    simp only [normSq3, dot3] at hsum
    fin_cases i <;> simp [Real.norm_eq_abs, abs_le] <;>
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hclosed hbdd)

/-- Intrinsic Riemannian geodesic distance `d_{S²}(p, ω) = arccos ⟨p, ω⟩` on `S²`. -/
noncomputable def sphereDist (p ω : UnitSphere2) : ℝ :=
  Real.arccos (dot3 p.1 ω.1)

/-- Open geodesic cap `B_p(ε) = { ω ∈ S² : d_{S²}(p, ω) < ε }` on `S²`. -/
def inGeodesicCap (p : UnitSphere2) (ε : ℝ) (ω : UnitSphere2) : Prop :=
  sphereDist p ω < ε

/-- Closed geodesic cap `B̄_p(ε) = { ω ∈ S² : d_{S²}(p, ω) ≤ ε }` on `S²`. -/
def inClosedGeodesicCap (p : UnitSphere2) (ε : ℝ) (ω : UnitSphere2) : Prop :=
  sphereDist p ω ≤ ε

lemma one_sub_cos_eq_two_sin_half_sq (ε : ℝ) :
    1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
  have h := Real.cos_two_mul (ε / 2)
  have h2 : 2 * (ε / 2) = ε := by ring
  rw [h2] at h
  have hsc := Real.sin_sq_add_cos_sq (ε / 2)
  linarith

lemma inGeodesicCap_iff_height_lt {p ω : UnitSphere2} {ε : ℝ}
    (h0 : 0 ≤ ε) (hpi : ε ≤ Real.pi) :
    inGeodesicCap p ε ω ↔ 1 - dot3 p.1 ω.1 < 1 - Real.cos ε := by
  unfold inGeodesicCap sphereDist
  have hmem := dot3_unit_mem_Icc p ω
  have hanti := Real.strictAntiOn_cos.lt_iff_gt ⟨h0, hpi⟩
    ⟨Real.arccos_nonneg (dot3 p.1 ω.1), Real.arccos_le_pi (dot3 p.1 ω.1)⟩
  rw [Real.cos_arccos hmem.1 hmem.2] at hanti
  rw [← hanti]
  constructor <;> intro h <;> linarith

lemma inClosedGeodesicCap_iff_height_le {p ω : UnitSphere2} {ε : ℝ}
    (h0 : 0 ≤ ε) (hpi : ε ≤ Real.pi) :
    inClosedGeodesicCap p ε ω ↔ 1 - dot3 p.1 ω.1 ≤ 1 - Real.cos ε := by
  unfold inClosedGeodesicCap sphereDist
  have hmem := dot3_unit_mem_Icc p ω
  have hanti := Real.strictAntiOn_cos.le_iff_ge ⟨h0, hpi⟩
    ⟨Real.arccos_nonneg (dot3 p.1 ω.1), Real.arccos_le_pi (dot3 p.1 ω.1)⟩
  rw [Real.cos_arccos hmem.1 hmem.2] at hanti
  rw [← hanti]
  constructor <;> intro h <;> linarith

/-! ## Degree-0 homogeneous extension, `∇_{S²}`, `Δ_{S²}`, and elliptic comparison on `S²` -/

/-- Canonical degree-0 homogeneous extension of `f : S² → ℝ` to `ℝ³ \ {0}` (0 at origin). -/
noncomputable def homogExt (f : UnitSphere2 → ℝ) (x : Vec3) : ℝ :=
  if hx : x = 0 then 0 else f (projSphere2 x hx)

lemma homogExt_coe_unit (f : UnitSphere2 → ℝ) (ω : UnitSphere2) :
    homogExt f ω.1 = f ω := by
  simp [homogExt, unit_coe_ne_zero ω, projSphere2_coe_unit]

lemma homogExt_eq_on_nonzero (f : UnitSphere2 → ℝ) {x : Vec3} (hx : x ≠ 0) :
    homogExt f x = f (projSphere2 x hx) := by
  simp [homogExt, hx]

/-- A function `f : S² → ℝ` is `C²` on `S²` when its degree-0 homogeneous extension is `C²`
on the punctured space `ℝ³ \ {0}`. -/
def IsC2OnSphere (f : UnitSphere2 → ℝ) : Prop :=
  ContDiffOn ℝ 2 (homogExt f) { x : Vec3 | x ≠ 0 }

lemma isOpen_nonzero_vec3 : IsOpen { x : Vec3 | x ≠ 0 } :=
  isOpen_compl_singleton

lemma IsC2OnSphere.continuous {f : UnitSphere2 → ℝ} (hf : IsC2OnSphere f) :
    Continuous f := by
  have hcont : ContinuousOn (homogExt f) { x : Vec3 | x ≠ 0 } :=
    hf.continuousOn
  have hcomp : Continuous (fun ω : UnitSphere2 => homogExt f ω.1) :=
    hcont.comp_continuous continuous_subtype_val (fun ω => unit_coe_ne_zero ω)
  simpa [homogExt_coe_unit] using hcomp

/-- Ambient partial derivative `∂_i F(x) = DF(x)(e_i)` on `ℝ³`. -/
noncomputable def partialDeriv3 (i : Fin 3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

/-- Intrinsic gradient vector `∇_{S²} f(ω) ∈ ℝ³` via degree-0 homogeneous extension. -/
noncomputable def sphereGradVec (f : UnitSphere2 → ℝ) (ω : UnitSphere2) : Vec3 :=
  fun i => partialDeriv3 i (homogExt f) ω.1

/-- Intrinsic squared gradient norm `|∇_{S²} f(ω)|²` on `(S², γ₀)`. -/
noncomputable def sphereGradSq (f : UnitSphere2 → ℝ) (ω : UnitSphere2) : ℝ :=
  ∑ i : Fin 3, (sphereGradVec f ω i) ^ 2

/-- Intrinsic Laplace–Beltrami operator `Δ_{S²} f(ω)` on `(S², γ₀)`. -/
noncomputable def sphereLaplacian (f : UnitSphere2 → ℝ) (ω : UnitSphere2) : ℝ :=
  ∑ i : Fin 3, partialDeriv3 i (partialDeriv3 i (homogExt f)) ω.1

lemma hasDerivAt_line_at {F : Vec3 → ℝ} {x : Vec3} (i : Fin 3) (t : ℝ)
    (hF : DifferentiableAt ℝ F (x + t • (Pi.single i 1 : Vec3))) :
    HasDerivAt (fun s : ℝ => F (x + s • (Pi.single i 1 : Vec3)))
      (partialDeriv3 i F (x + t • (Pi.single i 1 : Vec3))) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Vec3))
      (Pi.single i 1 : Vec3) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i 1 : Vec3)).const_add x
  exact HasFDerivAt.comp_hasDerivAt t hF.hasFDerivAt hlin

lemma contDiffAt_homogExt {f : UnitSphere2 → ℝ} (hf : IsC2OnSphere f)
    {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (homogExt f) x :=
  hf.contDiffAt (isOpen_nonzero_vec3.mem_nhds hx)

lemma differentiableAt_partialDeriv3_of_contDiffAt {F : Vec3 → ℝ} {x : Vec3}
    (i : Fin 3) (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (partialDeriv3 i F) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) x :=
    hF.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y (Pi.single i 1)) x :=
    h1.clm_apply contDiffAt_const
  exact h2.differentiableAt one_ne_zero

/-- Second-derivative nonpositivity of `Δ_{S²}` at any global maximum on `S²`. -/
theorem sphereLaplacian_nonpos_at_max {f : UnitSphere2 → ℝ} (hf : IsC2OnSphere f)
    {ω₀ : UnitSphere2} (hmax : ∀ ω : UnitSphere2, f ω ≤ f ω₀) :
    sphereLaplacian f ω₀ ≤ 0 := by
  unfold sphereLaplacian
  refine Finset.sum_nonpos fun i _ => ?_
  set e : Vec3 := Pi.single i 1
  set g : ℝ → ℝ := fun t => homogExt f (ω₀.1 + t • e)
  set gp : ℝ → ℝ := fun t => partialDeriv3 i (homogExt f) (ω₀.1 + t • e)
  have hnhds : { t : ℝ | ω₀.1 + t • e ≠ 0 } ∈ nhds (0 : ℝ) := by
    have hopen : IsOpen { t : ℝ | ω₀.1 + t • e ≠ 0 } :=
      isOpen_nonzero_vec3.preimage (continuous_const.add (continuous_id.smul continuous_const))
    exact hopen.mem_nhds (by simpa using unit_coe_ne_zero ω₀)
  have hg_max : IsLocalMax g 0 := by
    refine Filter.eventually_of_mem hnhds fun t ht => ?_
    change homogExt f (ω₀.1 + t • e) ≤ homogExt f (ω₀.1 + (0 : ℝ) • e)
    rw [zero_smul, add_zero, homogExt_coe_unit, homogExt_eq_on_nonzero f ht]
    exact hmax _
  have hderiv_ev : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g (gp t) t := by
    refine Filter.eventually_of_mem hnhds fun t ht => ?_
    have hdiff : DifferentiableAt ℝ (homogExt f) (ω₀.1 + t • e) :=
      (contDiffAt_homogExt hf ht).differentiableAt (by norm_num)
    exact hasDerivAt_line_at i t hdiff
  have hg0 : gp 0 = 0 := by
    have hd0 : HasDerivAt g (gp 0) 0 := hderiv_ev.self_of_nhds
    rw [← hd0.deriv, hg_max.deriv_eq_zero]
  have hgp_deriv : HasDerivAt gp (partialDeriv3 i (partialDeriv3 i (homogExt f)) ω₀.1) 0 := by
    have hdiff2 : DifferentiableAt ℝ (partialDeriv3 i (homogExt f)) (ω₀.1 + (0 : ℝ) • e) := by
      simpa using differentiableAt_partialDeriv3_of_contDiffAt i
        (contDiffAt_homogExt hf (unit_coe_ne_zero ω₀))
    simpa using hasDerivAt_line_at i 0 hdiff2
  by_contra hpos
  have hpos' : 0 < partialDeriv3 i (partialDeriv3 i (homogExt f)) ω₀.1 :=
    lt_of_not_ge hpos
  have hpos_right : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < gp t := by
    have hslope := hgp_deriv.tendsto_slope_zero_right
    have hlt := hslope.eventually (lt_mem_nhds hpos')
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht hgt
    rw [Set.mem_Ioi] at hgt
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    have hmul : 0 < t * (t⁻¹ * gp t) := mul_pos hgt ht
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hgt), one_mul] at hmul
  rcases Metric.eventually_nhds_iff.mp (hderiv_ev.and hg_max) with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp hpos_right with ⟨δ₂, hδ₂, hball₂⟩
  set t₀ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hg_le : g t₀ ≤ g 0 := (hball₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))).2
  have hcont_g : ContinuousOn g (Set.Icc 0 t₀) := by
    intro s hs
    refine ((hball₁ ?_).1.continuousAt).continuousWithinAt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
  have hderiv_g : ∀ s ∈ Set.Ioo 0 t₀, HasDerivAt g (gp s) s := by
    intro s hs
    refine (hball₁ ?_).1
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact lt_trans hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
  rcases exists_hasDerivAt_eq_slope g gp ht₀_pos hcont_g hderiv_g with ⟨c, hc, hslope_c⟩
  have hgp_c : 0 < gp c := by
    refine hball₂ ⟨?_, hc.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
  have : 0 < g t₀ - g 0 := by
    have hdiv : gp c = (g t₀ - g 0) / t₀ := by simpa using hslope_c
    rw [hdiv, lt_div_iff₀ ht₀_pos, zero_mul] at hgp_c
    exact hgp_c
  linarith

lemma isC2OnSphere_const (c : ℝ) : IsC2OnSphere (fun _ => c) := by
  refine (contDiffOn_const (c := c)).congr ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [homogExt, hx']

lemma isC2OnSphere_add {f₁ f₂ : UnitSphere2 → ℝ}
    (h₁ : IsC2OnSphere f₁) (h₂ : IsC2OnSphere f₂) :
    IsC2OnSphere (fun ω => f₁ ω + f₂ ω) := by
  refine (ContDiffOn.add h₁ h₂).congr ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [homogExt, hx']

lemma isC2OnSphere_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UnitSphere2 → ℝ)
    (hf : ∀ i ∈ s, IsC2OnSphere (f i)) :
    IsC2OnSphere (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isC2OnSphere_const 0
  | @insert a s ha ih =>
      have ha_c2 : IsC2OnSphere (f a) := hf a (Finset.mem_insert_self a s)
      have hs_c2 : IsC2OnSphere (fun ω => ∑ i ∈ s, f i ω) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using isC2OnSphere_add ha_c2 hs_c2

lemma isC2OnSphere_sub {f₁ f₂ : UnitSphere2 → ℝ}
    (h₁ : IsC2OnSphere f₁) (h₂ : IsC2OnSphere f₂) :
    IsC2OnSphere (fun ω => f₁ ω - f₂ ω) := by
  refine (ContDiffOn.sub h₁ h₂).congr ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [homogExt, hx']

lemma sphereLaplacian_const (c : ℝ) (ω : UnitSphere2) :
    sphereLaplacian (fun _ => c) ω = 0 := by
  unfold sphereLaplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  have heq2 : partialDeriv3 i (homogExt (fun _ => c)) =ᶠ[nhds ω.1] fun _ => 0 := by
    filter_upwards [isOpen_nonzero_vec3.mem_nhds (unit_coe_ne_zero ω)] with x hx
    have hx_eq : homogExt (fun _ => c) =ᶠ[nhds x] fun _ => c := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx] with y hy
      have hy' : y ≠ 0 := hy
      simp [homogExt, hy']
    unfold partialDeriv3
    rw [hx_eq.fderiv_eq]
    simp
  unfold partialDeriv3 at *
  rw [heq2.fderiv_eq]
  simp

lemma sphereLaplacian_add {f₁ f₂ : UnitSphere2 → ℝ}
    (h₁ : IsC2OnSphere f₁) (h₂ : IsC2OnSphere f₂) (ω : UnitSphere2) :
    sphereLaplacian (fun q => f₁ q + f₂ q) ω =
      sphereLaplacian f₁ ω + sphereLaplacian f₂ ω := by
  unfold sphereLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq2 : partialDeriv3 i (homogExt (fun q => f₁ q + f₂ q)) =ᶠ[nhds ω.1]
      fun x => partialDeriv3 i (homogExt f₁) x + partialDeriv3 i (homogExt f₂) x := by
    filter_upwards [isOpen_nonzero_vec3.mem_nhds (unit_coe_ne_zero ω)] with x hx
    have hx_eq : homogExt (fun q => f₁ q + f₂ q) =ᶠ[nhds x]
        fun y => homogExt f₁ y + homogExt f₂ y := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx] with y hy
      have hy' : y ≠ 0 := hy
      simp [homogExt, hy']
    unfold partialDeriv3
    rw [hx_eq.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (homogExt f₁) x :=
      (contDiffAt_homogExt h₁ hx).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (homogExt f₂) x :=
      (contDiffAt_homogExt h₂ hx).differentiableAt (by norm_num)
    change fderiv ℝ (homogExt f₁ + homogExt f₂) x (Pi.single i 1) = _
    rw [fderiv_add hd1 hd2]
    rfl
  unfold partialDeriv3 at *
  rw [heq2.fderiv_eq]
  have hdp1 : DifferentiableAt ℝ (fun x => fderiv ℝ (homogExt f₁) x (Pi.single i 1)) ω.1 :=
    differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_homogExt h₁ (unit_coe_ne_zero ω))
  have hdp2 : DifferentiableAt ℝ (fun x => fderiv ℝ (homogExt f₂) x (Pi.single i 1)) ω.1 :=
    differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_homogExt h₂ (unit_coe_ne_zero ω))
  change fderiv ℝ ((fun x => fderiv ℝ (homogExt f₁) x (Pi.single i 1)) +
      (fun x => fderiv ℝ (homogExt f₂) x (Pi.single i 1))) ω.1 (Pi.single i 1) = _
  rw [fderiv_add hdp1 hdp2]
  rfl

lemma sphereLaplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UnitSphere2 → ℝ)
    (hf : ∀ i ∈ s, IsC2OnSphere (f i)) (ω : UnitSphere2) :
    sphereLaplacian (fun q => ∑ i ∈ s, f i q) ω =
      ∑ i ∈ s, sphereLaplacian (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sphereLaplacian_const 0 ω
  | @insert a s ha ih =>
      have ha_c2 : IsC2OnSphere (f a) := hf a (Finset.mem_insert_self a s)
      have hs_c2 : IsC2OnSphere (fun q => ∑ i ∈ s, f i q) :=
        isC2OnSphere_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp only [Finset.sum_insert ha]
      rw [sphereLaplacian_add ha_c2 hs_c2 ω,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma sphereLaplacian_sub {f₁ f₂ : UnitSphere2 → ℝ}
    (h₁ : IsC2OnSphere f₁) (h₂ : IsC2OnSphere f₂) (ω : UnitSphere2) :
    sphereLaplacian (fun q => f₁ q - f₂ q) ω =
      sphereLaplacian f₁ ω - sphereLaplacian f₂ ω := by
  unfold sphereLaplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq2 : partialDeriv3 i (homogExt (fun q => f₁ q - f₂ q)) =ᶠ[nhds ω.1]
      fun x => partialDeriv3 i (homogExt f₁) x - partialDeriv3 i (homogExt f₂) x := by
    filter_upwards [isOpen_nonzero_vec3.mem_nhds (unit_coe_ne_zero ω)] with x hx
    have hx_eq : homogExt (fun q => f₁ q - f₂ q) =ᶠ[nhds x]
        fun y => homogExt f₁ y - homogExt f₂ y := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx] with y hy
      have hy' : y ≠ 0 := hy
      simp [homogExt, hy']
    unfold partialDeriv3
    rw [hx_eq.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (homogExt f₁) x :=
      (contDiffAt_homogExt h₁ hx).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (homogExt f₂) x :=
      (contDiffAt_homogExt h₂ hx).differentiableAt (by norm_num)
    change fderiv ℝ (homogExt f₁ - homogExt f₂) x (Pi.single i 1) = _
    rw [fderiv_sub hd1 hd2]
    rfl
  unfold partialDeriv3 at *
  rw [heq2.fderiv_eq]
  have hdp1 : DifferentiableAt ℝ (fun x => fderiv ℝ (homogExt f₁) x (Pi.single i 1)) ω.1 :=
    differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_homogExt h₁ (unit_coe_ne_zero ω))
  have hdp2 : DifferentiableAt ℝ (fun x => fderiv ℝ (homogExt f₂) x (Pi.single i 1)) ω.1 :=
    differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_homogExt h₂ (unit_coe_ne_zero ω))
  change fderiv ℝ ((fun x => fderiv ℝ (homogExt f₁) x (Pi.single i 1)) -
      (fun x => fderiv ℝ (homogExt f₂) x (Pi.single i 1))) ω.1 (Pi.single i 1) = _
  rw [fderiv_sub hdp1 hdp2]
  rfl

/-- **Global Semilinear Elliptic Lower-Barrier Comparison Principle on `S²`**:
Even when `M₀ ≥ 0` vanishes outside small caps, any strict subsolution
`Δ_{S²} φ_sub + 1 > (1/2) M₀ e^{φ_sub}` lies strictly below every supersolution/solution
`Δ_{S²} φ + 1 ≤ (1/2) M₀ e^{φ}` everywhere on `S²`. -/
theorem liouville_sub_lt_of_strict {φ_sub φ M₀ : UnitSphere2 → ℝ}
    (hsub_c2 : IsC2OnSphere φ_sub) (hφ_c2 : IsC2OnSphere φ)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hsub : ∀ ω, (1 / 2 : ℝ) * M₀ ω * Real.exp (φ_sub ω) < sphereLaplacian φ_sub ω + 1)
    (hφ : ∀ ω, sphereLaplacian φ ω + 1 ≤ (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) :
    ∀ ω : UnitSphere2, φ_sub ω < φ ω := by
  have hdiff_c2 : IsC2OnSphere (fun q => φ_sub q - φ q) := isC2OnSphere_sub hsub_c2 hφ_c2
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hdiff_c2.continuous.continuousOn with ⟨ω₀, -, hmax⟩
  have hlap_le : sphereLaplacian (fun q => φ_sub q - φ q) ω₀ ≤ 0 :=
    sphereLaplacian_nonpos_at_max hdiff_c2 (fun q => hmax (Set.mem_univ q))
  rw [sphereLaplacian_sub hsub_c2 hφ_c2 ω₀] at hlap_le
  have hlt₀ : φ_sub ω₀ < φ ω₀ := by
    by_contra hge
    have hge' : φ ω₀ ≤ φ_sub ω₀ := le_of_not_gt hge
    have hexp : Real.exp (φ ω₀) ≤ Real.exp (φ_sub ω₀) := Real.exp_le_exp.mpr hge'
    have hmul : (1 / 2 : ℝ) * M₀ ω₀ * Real.exp (φ ω₀) ≤
        (1 / 2 : ℝ) * M₀ ω₀ * Real.exp (φ_sub ω₀) :=
      mul_le_mul_of_nonneg_left hexp (by linarith [hM_nonneg ω₀])
    linarith [hsub ω₀, hφ ω₀]
  intro ω
  have hle : φ_sub ω - φ ω ≤ φ_sub ω₀ - φ ω₀ := hmax (Set.mem_univ ω)
  linarith

/-- **Global Semilinear Elliptic Upper-Barrier Comparison Principle on `S²`**:
Any strict supersolution `Δ_{S²} φ_sup + 1 < (1/2) M₀ e^{φ_sup}` lies strictly above every
subsolution/solution `Δ_{S²} φ + 1 ≥ (1/2) M₀ e^{φ}` everywhere on `S²`. -/
theorem liouville_lt_sup_of_strict {φ φ_sup M₀ : UnitSphere2 → ℝ}
    (hφ_c2 : IsC2OnSphere φ) (hsup_c2 : IsC2OnSphere φ_sup)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hφ : ∀ ω, (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω) ≤ sphereLaplacian φ ω + 1)
    (hsup : ∀ ω, sphereLaplacian φ_sup ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (φ_sup ω)) :
    ∀ ω : UnitSphere2, φ ω < φ_sup ω := by
  have hdiff_c2 : IsC2OnSphere (fun q => φ q - φ_sup q) := isC2OnSphere_sub hφ_c2 hsup_c2
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hdiff_c2.continuous.continuousOn with ⟨ω₀, -, hmax⟩
  have hlap_le : sphereLaplacian (fun q => φ q - φ_sup q) ω₀ ≤ 0 :=
    sphereLaplacian_nonpos_at_max hdiff_c2 (fun q => hmax (Set.mem_univ q))
  rw [sphereLaplacian_sub hφ_c2 hsup_c2 ω₀] at hlap_le
  have hlt₀ : φ ω₀ < φ_sup ω₀ := by
    by_contra hge
    have hge' : φ_sup ω₀ ≤ φ ω₀ := le_of_not_gt hge
    have hexp : Real.exp (φ_sup ω₀) ≤ Real.exp (φ ω₀) := Real.exp_le_exp.mpr hge'
    have hmul : (1 / 2 : ℝ) * M₀ ω₀ * Real.exp (φ_sup ω₀) ≤
        (1 / 2 : ℝ) * M₀ ω₀ * Real.exp (φ ω₀) :=
      mul_le_mul_of_nonneg_left hexp (by linarith [hM_nonneg ω₀])
    linarith [hφ ω₀, hsup ω₀]
  intro ω
  have hle : φ ω - φ_sup ω ≤ φ ω₀ - φ_sup ω₀ := hmax (Set.mem_univ ω)
  linarith

end TruthMines.AnisotropicTrappedSurfaces
