module

public import TruthMines.PlaquetteInfrared.Spin
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Uniform Wilson approximation with parameters

A separating functional on the space of continuous functions would give a
continuous scalar null vector of the Wilson operator by group translation.
The same argument is uniform in extra compact parameters. This matters for
resampling a layer while retaining its neighbours.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {I : Type} [Fintype I]

/-- Hahn--Banach in annihilator form for real continuous functions. -/
theorem test_dense (S : Submodule ℝ C(X, ℝ))
    (h : ∀ L : C(X, ℝ) →L[ℝ] ℝ, (∀ f ∈ S, L f = 0) → ∀ f, L f = 0) :
    Dense (S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  obtain ⟨L,a,ha,hL⟩ := geometric_hahn_banach_closed_point S.topologicalClosure.convex
    S.isClosed_topologicalClosure hf
  have hz : ∀ g ∈ S, L g = 0 := by
    intro g hg
    by_contra hn
    have hh := ha _ (S.topologicalClosure.smul_mem (a / L g)
      (S.le_topologicalClosure hg))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
    exact lt_irrefl _ hh
  rw [h L hz] at hL
  have h0 := ha _ S.topologicalClosure.zero_mem
  rw [map_zero] at h0
  exact lt_asymm hL h0

/-- Annihilate the translates of a test by testing the functional against
the convolution in the link argument. -/
theorem vanish {β : ℝ} (hβ : 0 < β) (L : C(X, ℝ) →L[ℝ] ℝ)
    (H : C(Spins I, C(X, ℝ)))
    (h : ∀ v, L (∫ u, kinetic β u v • H u ∂spinLaw I) = 0) :
    ∀ u, L (H u) = 0 := by
  let g : C(Spins I, ℝ) := ⟨fun u => L (H u), L.continuous.comp H.continuous⟩
  have hg : g = 0 := by
    apply separates hβ
    intro v
    have hi : Integrable (fun u => kinetic β u v • H u) (spinLaw I) :=
      int_of_cont ((cont_kinetic β continuous_id continuous_const).smul H.continuous)
    have hv := h v
    rw [← L.integral_comp_comm (φ := fun u => kinetic β u v • H u) hi] at hv
    simp only [map_smul, smul_eq_mul] at hv
    simpa only [g, ContinuousMap.coe_mk, (gram_kinetic hβ.le).symm v] using hv
  exact fun u => DFunLike.congr_fun hg u

/-- Move the averaging variable to the right, then to the left, of a link
configuration. Neither step changes product Haar measure. -/
theorem shifted_eq (β : ℝ) (x v : Spins I) (f : Spins I → ℝ) :
    (∫ u, kinetic β u v * f (u*x) ∂spinLaw I) =
      ∫ y, kinetic β x y * f (v*y) ∂spinLaw I := by
  rw [← integral_mul_right_eq_self (fun u => kinetic β u v * f (u*x)) x⁻¹,
    ← integral_mul_left_eq_self (fun y => kinetic β (y*x⁻¹) v * f (y*x⁻¹*x)) v]
  simp only [kinetic_move, inv_mul_cancel_left, inv_mul_cancel_right]

theorem tests_dense {β : ℝ} (hβ : 0 < β) :
    Dense ((gram_kinetic (I := I) hβ.le).tests : Set C(Spins I, ℝ)) := by
  apply test_dense
  intro L hL f
  let H : C(Spins I, C(Spins I, ℝ)) :=
    ContinuousMap.curry ⟨fun p => f (p.1*p.2), f.continuous.comp (continuous_fst.mul continuous_snd)⟩
  have he : H 1 = f := by ext x; change f (1*x) = f x; rw [one_mul]
  rw [← he]
  refine vanish hβ L H ?_ 1
  intro v
  let R : C(Spins I, C(Spins I, ℝ)) :=
    ContinuousMap.curry ⟨fun p => f (v*p.1) * kinetic β p.2 p.1,
      (f.continuous.comp (continuous_const.mul continuous_fst)).mul
        (cont_kinetic β continuous_snd continuous_fst)⟩
  have hr (y : Spins I) : L (R y) = 0 := by
    apply hL
    exact (gram_kinetic hβ.le).tests.smul_mem (f (v*y))
      ((gram_kinetic hβ.le).mem_tests y (kinetic_pos β y y)
        (cont_kinetic β continuous_id continuous_const))
  have h1 : Integrable R (spinLaw I) := int_of_cont R.continuous
  have h2 : Integrable (fun u => kinetic β u v • H u) (spinLaw I) :=
    int_of_cont ((cont_kinetic β continuous_id continuous_const).smul H.continuous)
  have heq : (∫ u, kinetic β u v • H u ∂spinLaw I) = ∫ y, R y ∂spinLaw I := by
    ext x
    rw [ContinuousMap.integral_apply h2, ContinuousMap.integral_apply h1]
    change (∫ u, kinetic β u v * f (u*x) ∂spinLaw I) =
      ∫ y, f (v*y) * kinetic β x y ∂spinLaw I
    rw [shifted_eq]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [heq, ← L.integral_comp_comm h1]
  simp only [hr, integral_zero]

/-- Convolution in the last variable alone. -/
def smear (β : ℝ) : Module.End ℝ C(X × Spins I, ℝ) where
  toFun f := ⟨fun p => ∫ y, kinetic β p.2 y * f (p.1,y) ∂spinLaw I,
    cont_int _ ((cont_kinetic β (continuous_snd.comp continuous_fst) continuous_snd).mul
      (f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  map_add' f g := by
    ext p
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
    have hi (F : C(X × Spins I, ℝ)) :
        Integrable (fun y => kinetic β p.2 y * F (p.1,y)) (spinLaw I) :=
      int_of_cont ((cont_kinetic β continuous_const continuous_id).mul
        (F.continuous.comp (continuous_const.prodMk continuous_id)))
    exact integral_add (hi f) (hi g)
  map_smul' c f := by
    ext p
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_left_comm (kinetic β _ _) c, integral_const_mul]

theorem smear_dense {β : ℝ} (hβ : 0 < β) : DenseRange (smear (X := X) (I := I) β) := by
  apply test_dense (LinearMap.range (smear β))
  intro L hL f
  let H : C(Spins I, C(X × Spins I, ℝ)) :=
    ContinuousMap.curry ⟨fun p => f (p.2.1,p.1*p.2.2),
      f.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.mul (continuous_snd.comp continuous_snd)))⟩
  have he : H 1 = f := by ext ⟨a,x⟩; change f (a,1*x) = f (a,x); rw [one_mul]
  rw [← he]
  refine vanish hβ L H ?_ 1
  intro v
  apply hL
  refine ⟨H v, ?_⟩
  ext ⟨a,x⟩
  have hi : Integrable (fun u => kinetic β u v • H u) (spinLaw I) :=
    int_of_cont ((cont_kinetic β continuous_id continuous_const).smul H.continuous)
  rw [ContinuousMap.integral_apply hi]
  exact (shifted_eq β x v (fun u => f (a,u))).symm

end TruthMines.PlaquetteInfrared
