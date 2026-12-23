
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Distribution.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

open scoped BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

noncomputable section

namespace WightmanLightConeProbe

abbrev M := Euclidean4
abbrev Spatial := Fin 3 → ℝ

def sp (x : M) : Spatial := fun i => x i.succ

def point (t : ℝ) (z : Spatial) : M := WithLp.toLp 2 (Fin.cons t z)

@[simp] theorem point_time (t : ℝ) (z : Spatial) : point t z 0 = t := rfl
@[simp] theorem point_space (t : ℝ) (z : Spatial) : sp (point t z) = z := rfl
@[simp] theorem point_decompose (x : M) : point (x 0) (sp x) = x := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem sp_add (x y : M) : sp (x+y) = sp x+sp y := rfl
@[simp] theorem sp_smul (c : ℝ) (x : M) : sp (c • x) = c • sp x := rfl

def dot (u : Spatial) : Spatial →ₗ[ℝ] ℝ where
  toFun z := ∑ i : Fin 3, u i * z i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

abbrev Perp (u : Spatial) := LinearMap.ker (dot u)

def chop (u : Spatial) (hu : dot u u = 1) (z : Spatial) : Perp u :=
  ⟨z - dot u z • u, by simp [LinearMap.mem_ker, smul_eq_mul, hu]⟩

private theorem chop_gram (u : Spatial) (hu : dot u u = 1) (z w : Spatial) :
    (∑ i : Fin 3, ((chop u hu z : Perp u) : Spatial) i * ((chop u hu w : Perp u) : Spatial) i) =
      (∑ i : Fin 3, z i * w i) - dot u z * dot u w := by
  let s := dot u z
  let t := dot u w
  change (∑ i : Fin 3, (z i - s * u i) * (w i - t * u i)) = (∑ i : Fin 3, z i * w i) - s*t
  calc
    _ = (∑ i : Fin 3, z i*w i) - s*(∑ i : Fin 3, u i*w i) -
        t*(∑ i : Fin 3, u i*z i) + s*t*(∑ i : Fin 3, u i*u i) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      change _ - s*t - t*s + s*t*dot u u = _
      rw [hu]
      ring

def splitLight (u : Spatial) (hu : dot u u = 1) : M ≃ₗ[ℝ] (ℝ × ℝ) × Perp u where
  toFun x := (((x 0 + dot u (sp x))/2, (x 0 - dot u (sp x))/2), chop u hu (sp x))
  invFun p := point (p.1.1+p.1.2) ((p.2 : Spatial) + (p.1.1-p.1.2) • u)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (x 0 + dot u (sp x))/2 + (x 0 - dot u (sp x))/2 = x 0
      ring
    · change x j.succ - dot u (sp x)*u j +
        ((x 0+dot u (sp x))/2 - (x 0-dot u (sp x))/2)*u j = x j.succ
      ring
  right_inv p := by
    let z : Spatial := (p.2 : Spatial) + (p.1.1-p.1.2) • u
    have hp : dot u (p.2 : Spatial) = 0 := LinearMap.mem_ker.mp p.2.property
    have hz : dot u z = p.1.1-p.1.2 := by
      simp [z, hp, hu, smul_eq_mul]
    apply Prod.ext
    · change (((p.1.1+p.1.2)+dot u z)/2, ((p.1.1+p.1.2)-dot u z)/2) = p.1
      rw [hz]
      exact Prod.ext (by ring) (by ring)
    · apply Subtype.ext
      change z - dot u z • u = (p.2 : Spatial)
      rw [hz]
      dsimp [z]
      abel
  map_add' x y := by
    apply Prod.ext
    · change ((((x+y) 0 + dot u (sp (x+y)))/2), (((x+y) 0 - dot u (sp (x+y)))/2)) = _
      apply Prod.ext
      · change ((x 0+y 0) + dot u (sp (x+y)))/2 =
          (x 0+dot u (sp x))/2+(y 0+dot u (sp y))/2
        rw [sp_add, map_add]
        ring
      · change ((x 0+y 0) - dot u (sp (x+y)))/2 =
          (x 0-dot u (sp x))/2+(y 0-dot u (sp y))/2
        rw [sp_add, map_add]
        ring
    · apply Subtype.ext
      change sp (x+y) - dot u (sp (x+y)) • u =
        (sp x - dot u (sp x) • u) + (sp y - dot u (sp y) • u)
      rw [sp_add, map_add, add_smul]
      abel
  map_smul' r x := by
    apply Prod.ext
    · apply Prod.ext
      · change (r*x 0 + dot u (sp (r • x)))/2 = r*((x 0+dot u (sp x))/2)
        rw [sp_smul, map_smul, smul_eq_mul]
        ring
      · change (r*x 0 - dot u (sp (r • x)))/2 = r*((x 0-dot u (sp x))/2)
        rw [sp_smul, map_smul, smul_eq_mul]
        ring
    · apply Subtype.ext
      change sp (r • x) - dot u (sp (r • x)) • u =
        r • (sp x - dot u (sp x) • u)
      rw [sp_smul, map_smul, smul_sub, smul_smul, smul_eq_mul]

theorem time_split (u : Spatial) (hu : dot u u = 1) (x : M) :
    x 0 = (splitLight u hu x).1.1+(splitLight u hu x).1.2 := by
  change x 0 = (x 0+dot u (sp x))/2+(x 0-dot u (sp x))/2
  ring

def intervalSquare (x : M) : ℝ := x 0 ^ 2 - ∑ i : Fin 3, x i.succ ^ 2

def forwardCone : Set M := {p | 0 ≤ p 0 ∧ 0 ≤ intervalSquare p}

theorem lorentz_split (u : Spatial) (hu : dot u u = 1) (x : M) :
    intervalSquare x =
      4*(splitLight u hu x).1.1*(splitLight u hu x).1.2 -
        ∑ i : Fin 3, ((splitLight u hu x).2 : Spatial) i ^ 2 := by
  change x 0^2-(∑ i : Fin 3, (sp x) i^2) =
    4*((x 0+dot u (sp x))/2)*((x 0-dot u (sp x))/2) -
      ∑ i : Fin 3, ((chop u hu (sp x) : Perp u) : Spatial) i^2
  simp only [pow_two]
  rw [chop_gram]
  ring

theorem euclidean_split (u : Spatial) (hu : dot u u = 1) (x y : M) :
    inner ℝ x y = 2*(splitLight u hu x).1.1*(splitLight u hu y).1.1 +
      2*(splitLight u hu x).1.2*(splitLight u hu y).1.2 +
      ∑ i : Fin 3, ((splitLight u hu x).2 : Spatial) i * ((splitLight u hu y).2 : Spatial) i := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [mul_comm (y 0) (x 0)]
  have hs : (∑ i : Fin 3, y i.succ * x i.succ) = ∑ i : Fin 3, (sp x) i * (sp y) i := by
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [hs]
  change x 0*y 0 + (∑ i : Fin 3, (sp x) i*(sp y) i) =
    2*((x 0+dot u (sp x))/2)*((y 0+dot u (sp y))/2) +
    2*((x 0-dot u (sp x))/2)*((y 0-dot u (sp y))/2) +
      ∑ i : Fin 3, ((chop u hu (sp x) : Perp u) : Spatial) i *
        ((chop u hu (sp y) : Perp u) : Spatial) i
  rw [chop_gram]
  ring

def lineScale (r : ℝ) (hr : r ≠ 0) : ℝ ≃ₗ[ℝ] ℝ where
  toFun x := r*x
  invFun x := r⁻¹*x
  left_inv x := by
    change r⁻¹*(r*x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  right_inv x := by
    change r*(r⁻¹*x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  map_add' _ _ := mul_add ..
  map_smul' c x := by simp only [smul_eq_mul, RingHom.id_apply]; ring

private theorem lineScale_det (r : ℝ) (hr : r ≠ 0) :
    (lineScale r hr).toLinearMap.det = r := LinearMap.det_mulLeft r

def dilation (u : Spatial) (r : ℝ) (hr : r ≠ 0) : ((ℝ × ℝ) × Perp u) ≃ₗ[ℝ] ((ℝ × ℝ) × Perp u) :=
  ((lineScale r hr).prodCongr (lineScale r⁻¹ (inv_ne_zero hr))).prodCongr
    (LinearEquiv.refl ℝ (Perp u))

private theorem dilation_det (u : Spatial) (r : ℝ) (hr : r ≠ 0) :
    (dilation u r hr).toLinearMap.det = 1 := by
  change (LinearMap.prodMap
    (LinearMap.prodMap (lineScale r hr).toLinearMap (lineScale r⁻¹ (inv_ne_zero hr)).toLinearMap)
      (LinearMap.id : Perp u →ₗ[ℝ] Perp u)).det = 1
  rw [LinearMap.det_prodMap, LinearMap.det_prodMap, lineScale_det, lineScale_det,
    LinearMap.det_id, mul_inv_cancel₀ hr, mul_one]

/-- Arbitrary-direction proper, time-orientation preserving Lorentz boosts,
diagonal in genuine null coordinates. -/
def boost (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : r ≠ 0) : M ≃ₗ[ℝ] M :=
  ((splitLight u hu).trans (dilation u r hr)).trans (splitLight u hu).symm

theorem split_boost (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : r ≠ 0) (x : M) :
    splitLight u hu (boost u hu r hr x) =
      ((r*(splitLight u hu x).1.1, r⁻¹*(splitLight u hu x).1.2), (splitLight u hu x).2) := by
  simp only [boost, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem boost_det (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : r ≠ 0) :
    (boost u hu r hr).toLinearMap.det = 1 := by
  have h := LinearMap.det_conj (dilation u r hr).toLinearMap (splitLight u hu).symm
  exact h.trans (dilation_det u r hr)

theorem boost_interval (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : r ≠ 0) (x : M) :
    intervalSquare (boost u hu r hr x) = intervalSquare x := by
  rw [lorentz_split u hu (boost u hu r hr x), lorentz_split u hu x, split_boost]
  simp only
  have hi := mul_inv_cancel₀ hr
  linear_combination (4*(splitLight u hu x).1.1*(splitLight u hu x).1.2)*hi

theorem boost_symmetric (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : r ≠ 0) (x y : M) :
    inner ℝ (boost u hu r hr x) y = inner ℝ x (boost u hu r hr y) := by
  rw [euclidean_split u hu (boost u hu r hr x) y,
    euclidean_split u hu x (boost u hu r hr y), split_boost, split_boost]
  ring

private theorem future_split (u : Spatial) (hu : dot u u = 1) (x : M) :
    x ∈ forwardCone ↔ 0 ≤ (splitLight u hu x).1.1 ∧
      0 ≤ (splitLight u hu x).1.2 ∧ 0 ≤ intervalSquare x := by
  change (0 ≤ x 0 ∧ 0 ≤ intervalSquare x) ↔ _
  rw [time_split u hu x]
  constructor
  · rintro ⟨ht,hQ⟩
    have hs : 0 ≤ ∑ i : Fin 3, ((splitLight u hu x).2 : Spatial) i^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [lorentz_split u hu x] at hQ
    have hprod : 0 ≤ (splitLight u hu x).1.1 * (splitLight u hu x).1.2 := by nlinarith
    refine ⟨?_,?_,?_⟩
    · by_contra! hl
      have hr : 0 < (splitLight u hu x).1.2 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hl hr)
    · by_contra! hr
      have hl : 0 < (splitLight u hu x).1.1 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hl hr)
    · rw [lorentz_split u hu x]
      exact hQ
  · rintro ⟨h₁,h₂,hQ⟩
    exact ⟨add_nonneg h₁ h₂,hQ⟩

theorem boost_future_iff (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : 0 < r) (x : M) :
    boost u hu r hr.ne' x ∈ forwardCone ↔ x ∈ forwardCone := by
  rw [future_split u hu (boost u hu r hr.ne' x), future_split u hu x,
    split_boost, boost_interval]
  simp only [mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left (inv_pos.mpr hr)]

#print axioms boost_det
#print axioms boost_interval
#print axioms boost_symmetric
#print axioms boost_future_iff

private theorem normalize_direction {z : Spatial} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ρ^2 = ∑ i : Fin 3, z i^2) :
    let u : Spatial := fun i => z i / ρ
    dot u u = 1 ∧ dot u z = ρ := by
  intro u
  have h₁ : dot u u = (∑ i : Fin 3, z i^2) / ρ^2 := by
    change (∑ i : Fin 3, u i * u i) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (z i / ρ) * (z i / ρ) = z i^2 / ρ^2
    ring
  have h₂ : dot u z = (∑ i : Fin 3, z i^2) / ρ := by
    change (∑ i : Fin 3, u i * z i) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (z i / ρ) * z i = z i^2 / ρ
    ring
  rw [h₁,h₂,← hs]
  constructor
  · exact div_self (pow_ne_zero _ hρ.ne')
  · field_simp [hρ.ne']

/-- Every spacelike point with nonnegative coordinate energy is sent to negative
coordinate energy by a genuine proper boost. This is uniform over spatial
directions, not only the coordinate-axis special case. -/
theorem boost_separator {p : M} (ht : 0 ≤ p 0) (hp : p ∉ forwardCone) :
    ∃ (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : 0 < r),
      boost u hu r hr.ne' p 0 < 0 := by
  let z : Spatial := sp p
  let ρ := Real.sqrt (∑ i : Fin 3, z i^2)
  have hρ2 : ρ^2 = ∑ i : Fin 3, z i^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hQ : intervalSquare p < 0 := by
    by_contra! hx
    exact hp ⟨ht,hx⟩
  change p 0^2 - (∑ i : Fin 3, z i^2) < 0 at hQ
  rw [← hρ2] at hQ
  have htr : p 0 < ρ := by nlinarith
  have hρ : 0 < ρ := ht.trans_lt htr
  let u : Spatial := fun i => z i / ρ
  obtain ⟨hu,huz⟩ := normalize_direction hρ hρ2
  let l : ℝ := (splitLight u hu p).1.1
  let r₀ : ℝ := (splitLight u hu p).1.2
  have hl : 0 ≤ l := by
    change 0 ≤ (p 0+dot u z)/2
    rw [huz]
    positivity
  have hr₀ : r₀ < 0 := by
    change (p 0-dot u z)/2 < 0
    rw [huz]
    linarith
  have hL : 0 < l+1 := by linarith
  let r := Real.sqrt ((-r₀)/(l+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hr₀) hL)
  have hrsq : r^2 = (-r₀)/(l+1) := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hr₀.le) hL.le)
  refine ⟨u,hu,r,hr,?_⟩
  rw [time_split u hu (boost u hu r hr.ne' p), split_boost]
  change r*l+r⁻¹*r₀ < 0
  have haux : r * (r*l+r⁻¹*r₀) = r₀/(l+1) := by
    calc
      _ = r^2*l + (r*r⁻¹)*r₀ := by ring
      _ = ((-r₀)/(l+1))*l + r₀ := by rw [hrsq, mul_inv_cancel₀ hr.ne', one_mul]
      _ = _ := by
        field_simp [hL.ne']
        ring
  exact lt_of_mul_lt_mul_left (by rw [haux, mul_zero]; exact div_neg_of_neg_of_pos hr₀ hL) hr.le

#print axioms boost_separator

open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform ENNReal

abbrev ST := 𝓢(M,ℂ)

def halfSpace (A : M → M) : Set M := {p | 0 ≤ A p 0}

theorem halfSpace_closed {A : M → M} (hA : Continuous A) : IsClosed (halfSpace A) :=
  isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp hA)

/-- Testwise version of containment of the Fourier support of a bounded
coefficient. The next definitions identify it with actual distributional support. -/
def VanishesOutside (f : M → ℂ) (S : Set M) : Prop :=
  ∀ q : ST, tsupport (q : M → ℂ) ⊆ Sᶜ → ∫ x, (𝓕 q) x * f x = 0

theorem preserveVolume (A : M ≃L[ℝ] M) (hA : A.toLinearMap.det = 1) :
    MeasurePreserving A volume volume := by
  refine ⟨A.continuous.measurable, ?_⟩
  change Measure.map (A.toLinearMap : M → M) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hA]; exact one_ne_zero),
    hA, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

/-- Fourier covariance for the actual volume-preserving self-adjoint linear
boost. In particular this uses the real 4D Fourier transform, not four
separate one-dimensional spectral assertions. -/
theorem fourier_reparam (A : M ≃L[ℝ] M) (hA : A.toLinearMap.det = 1)
    (hS : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (q : ST) (t : M) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q)) t = (𝓕 q) (A t) := by
  change 𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q : ST) : M → ℂ) t =
    𝓕 (q : M → ℂ) (A t)
  rw [Real.fourier_eq', Real.fourier_eq']
  let F : M → ℂ := fun x => Complex.exp (↑(-2*Real.pi*inner ℝ x t)*Complex.I) • q (A.symm x)
  calc
    (∫ x : M, Complex.exp (↑(-2*Real.pi*inner ℝ x t)*Complex.I) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q) x) = ∫ x, F x := rfl
    _ = ∫ x, F (A x) := ((preserveVolume A hA).integral_comp
      A.toHomeomorph.toMeasurableEquiv.measurableEmbedding F).symm
    _ = _ := by simp only [F, hS, A.symm_apply_apply]

theorem spectrum_from_reparam (f : M → ℂ) (A : M ≃L[ℝ] M)
    (hA : A.toLinearMap.det = 1) (hS : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (h : VanishesOutside (f ∘ A) (halfSpace id)) :
    VanishesOutside f (halfSpace A) := by
  intro q hq
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q
  have hp : tsupport (ψ : M → ℂ) ⊆ (halfSpace id)ᶜ := by
    change tsupport ((q : M → ℂ) ∘ (A.symm.toHomeomorph : M → M)) ⊆ _
    rw [tsupport_comp_eq_preimage (q : M → ℂ) A.symm.toHomeomorph]
    intro p hp
    change A.symm p ∈ tsupport (q : M → ℂ) at hp
    have hr := hq hp
    change ¬ 0 ≤ A (A.symm p) 0 at hr
    change ¬ 0 ≤ p 0
    rwa [A.apply_symm_apply] at hr
  have hh := h ψ hp
  have he : (∫ t : M, (𝓕 ψ) t * (f ∘ A) t) = ∫ t : M, (𝓕 q) (A t) * f (A t) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q)) t * f (A t) = _
      rw [fourier_reparam A hA hS q t]
  have he₂ : (∫ t : M, (𝓕 q) (A t) * f (A t)) = ∫ t : M, (𝓕 q) t * f t :=
    (preserveVolume A hA).integral_comp
      A.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun t => (𝓕 q) t * f t)
  rwa [he, he₂] at hh

def embeddedCoeff (f : M → ℂ) (h : MemLp f ∞ volume) : 𝓢'(M,ℂ) :=
  Lp.toTemperedDistribution (h.toLp f)

theorem coeff_fourier_eval (f : M → ℂ) (h : MemLp f ∞ volume) (q : ST) :
    (𝓕 (embeddedCoeff f h)) q = ∫ x : M, (𝓕 q) x * f x := by
  rw [TemperedDistribution.fourier_apply]
  change Lp.toTemperedDistribution (h.toLp f) (𝓕 q) = _
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

theorem support_subset_of_testSupply (f : M → ℂ) (hf : MemLp f ∞ volume) {S : Set M}
    (hS : IsClosed S) (h : VanishesOutside f S) :
    Distribution.dsupport (fun q : ST => (𝓕 (embeddedCoeff f hf)) q) ⊆ S := by
  apply Set.sInter_subset_of_mem
  refine ⟨?_, hS⟩
  intro q hq
  change (𝓕 (embeddedCoeff f hf)) q = 0
  rw [coeff_fourier_eval]
  exact h q hq

/-- Energy positivity in all boosted frames implies the actual forward-cone
condition of the four-dimensional Fourier transform of the coefficient.
For a Hilbert-space group representation the boosted conditions follow from
the single positive-energy assertion by covariance of matrix coefficients. -/
theorem forwardCone_of_energy_in_frames (f : M → ℂ) (hf : MemLp f ∞ volume)
    (h₀ : VanishesOutside f (halfSpace id))
    (hb : ∀ (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : 0 < r),
      VanishesOutside (f ∘ (boost u hu r hr.ne' : M → M)) (halfSpace id)) :
    Distribution.dsupport (fun q : ST => (𝓕 (embeddedCoeff f hf)) q) ⊆ forwardCone := by
  intro p hp
  have ht : 0 ≤ p 0 := support_subset_of_testSupply f hf (halfSpace_closed continuous_id) h₀ hp
  by_contra! h
  obtain ⟨u,hu,r,hr,hneg⟩ := boost_separator ht h
  let E := (boost u hu r hr.ne').toContinuousLinearEquiv
  have hdet : E.toLinearMap.det = 1 := boost_det u hu r hr.ne'
  have hS (x y : M) : inner ℝ (E x) y = inner ℝ x (E y) := boost_symmetric u hu r hr.ne' x y
  have hF := spectrum_from_reparam f E hdet hS (hb u hu r hr)
  have ss := support_subset_of_testSupply f hf (halfSpace_closed E.continuous) hF hp
  exact (not_lt_of_ge ss) hneg

#print axioms forwardCone_of_energy_in_frames

end WightmanLightConeProbe
