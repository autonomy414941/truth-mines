module

public import TruthMines.Core.Geometry.Hodge.Pure.Basic

/-!
# Orthogonal splitting for polarizable pure Hodge structures

We prove the semisimplicity statement for pure rational Hodge structures.
A polarization restricts nondegenerately to every sub-Hodge structure, and
the rational orthogonal complement is again a sub-Hodge structure. This
construction uses neither the algebraicity of any projector nor an inverse to
a map of Hodge structures as an assumption.

See C. Voisin, *Hodge and generalized Hodge conjectures, coniveau and
algebraic cycles*, J. Open Math. Probl. 1 (2025), Proposition 2.11,
DOI 10.56994/jomp.001.001.002.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {w : ℤ}
variable {H : PureHodge V w} {K : PureHodge U w}

/-- A polarization in the convention with the weight-dependent sign absorbed
in the rational bilinear form. The adjoint identity is the first bilinear
relation. The positivity test is imposed on each nonzero Hodge component. -/
structure IsPolarization (H : PureHodge V w) (Q : LinearMap.BilinForm ℚ V) : Prop where
  /-- Symmetric in even weight and alternating in odd weight. -/
  symmetry : ∀ x y, Q y x = (-1 : ℚ) ^ w * Q x y
  /-- Only complementary types pair. -/
  adjoint : ∀ p x y, Q.baseChange ℂ (H.proj p x) y = Q.baseChange ℂ x (H.proj (w - p) y)
  /-- The complex expression is real by the symmetry and conjugation laws. -/
  positive : ∀ p z, H.proj p z ≠ 0 →
    0 < (Complex.I ^ (2 * p - w) *
      Q.baseChange ℂ (H.proj p z) (conjugation (H.proj p z))).re

/-- Existence of a rational polarization. -/
def Polarizable (H : PureHodge V w) : Prop := ∃ Q, H.IsPolarization Q

variable {Q : LinearMap.BilinForm ℚ V} {W : Submodule ℚ V}

namespace IsPolarization

theorem isRefl (hQ : H.IsPolarization Q) : Q.IsRefl := by
  intro x y hxy
  rw [hQ.symmetry, hxy, mul_zero]

/-- Positivity rules out a left radical on the complexification of a Hodge subspace. -/
theorem eq_zero_of_pairing_eq_zero (hQ : H.IsPolarization Q) (hW : H.IsSub W)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ W.baseChange ℂ)
    (h : ∀ y ∈ W.baseChange ℂ, Q.baseChange ℂ x y = 0) : x = 0 := by
  apply H.eq_zero_of_proj_eq_zero
  intro p
  by_contra hp
  have hpos := hQ.positive p x hp
  have hy := hW (w - p) _ (conjugation_mem (hW p x hx))
  rw [hQ.adjoint, h _ hy, mul_zero, Complex.zero_re] at hpos
  exact (lt_irrefl _) hpos

theorem pairing_eq_zero (hQ : H.IsPolarization Q) {x y : ℂ ⊗[ℚ] V}
    (hx : x ∈ (Q.orthogonal W).baseChange ℂ) (hy : y ∈ W.baseChange ℂ) :
    Q.baseChange ℂ x y = 0 := by
  refine complexification_induction (P := fun u => Q.baseChange ℂ u y = 0) hx ?_ ?_
  · intro a u hu
    refine complexification_induction (P := fun v => Q.baseChange ℂ (a ⊗ₜ[ℚ] u) v = 0)
      hy ?_ ?_
    · intro b v hv
      rw [LinearMap.BilinForm.baseChange_tmul, hQ.isRefl v u (LinearMap.BilinForm.mem_orthogonal_iff.mp hu v hv),
        zero_smul]
    · intro v v' hv hv'
      rw [map_add, hv, hv', add_zero]
  · intro u u' hu hu'
    rw [map_add, add_apply, hu, hu', add_zero]

theorem isCompl (hQ : H.IsPolarization Q) (hW : H.IsSub W) :
    IsCompl W (Q.orthogonal W) := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hQ.isRefl).mpr
  refine Submodule.disjoint_def.mpr fun x hx hx' => one_tmul_eq_zero.mp ?_
  apply hQ.eq_zero_of_pairing_eq_zero hW (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  exact fun _ hy => hQ.pairing_eq_zero (Submodule.tmul_mem_baseChange_of_mem 1 hx') hy

theorem restrict_nondegenerate (hQ : H.IsPolarization Q) (hW : H.IsSub W) :
    (Q.restrict W).Nondegenerate :=
  (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hQ.isRefl).mpr (hQ.isCompl hW)

/-- Nondegeneracy follows from positivity even though it is not a field of the definition. -/
theorem nondegenerate (hQ : H.IsPolarization Q) : Q.Nondegenerate := by
  have h : ∀ x : V, (∀ y, Q x y = 0) → x = 0 := by
    intro x hx
    have hperp : x ∈ Q.orthogonal ⊤ :=
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y _ => hQ.isRefl x y (hx y)
    exact Submodule.disjoint_def.mp (hQ.isCompl H.isSub_top).disjoint x Submodule.mem_top hperp
  exact ⟨h, fun y hy => h y (fun x => hQ.isRefl x y (hy x))⟩

theorem mem_orthogonal_iff (hQ : H.IsPolarization Q) (hW : H.IsSub W) {z : ℂ ⊗[ℚ] V} :
    z ∈ (Q.orthogonal W).baseChange ℂ ↔ ∀ y ∈ W.baseChange ℂ, Q.baseChange ℂ z y = 0 := by
  refine ⟨fun hz _ hy => hQ.pairing_eq_zero hz hy, fun hz => ?_⟩
  have htop : z ∈ W.baseChange ℂ ⊔ (Q.orthogonal W).baseChange ℂ := by
    rw [← complexification_sup, (hQ.isCompl hW).sup_eq_top, Submodule.baseChange_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp htop
  have hu0 : u = 0 := by
    apply hQ.eq_zero_of_pairing_eq_zero hW hu
    intro y hy
    have h := hz y hy
    rw [map_add, add_apply, hQ.pairing_eq_zero hv hy, add_zero] at h
    exact h
  rwa [hu0, zero_add]

theorem isSub_orthogonal (hQ : H.IsPolarization Q) (hW : H.IsSub W) :
    H.IsSub (Q.orthogonal W) := by
  intro p z hz
  apply (hQ.mem_orthogonal_iff hW).mpr
  intro y hy
  rw [hQ.adjoint]
  exact hQ.pairing_eq_zero hz (hW _ _ hy)

end IsPolarization

/-- Semisimplicity of polarizable pure rational Hodge structures. -/
theorem Polarizable.exists_isCompl (hH : H.Polarizable) (hW : H.IsSub W) :
    ∃ T : Submodule ℚ V, H.IsSub T ∧ IsCompl W T := by
  obtain ⟨Q, hQ⟩ := hH
  exact ⟨_, hQ.isSub_orthogonal hW, hQ.isCompl hW⟩

end PureHodge

end TruthMines.Core.Geometry.Hodge
