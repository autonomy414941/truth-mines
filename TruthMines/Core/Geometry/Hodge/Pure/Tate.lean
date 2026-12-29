module

public import TruthMines.Core.Geometry.Hodge.Pure.Strictness

/-!
# Tate twists and lifting through a map of type (d,d)

We model the twist by ℚ(−d) on the same rational vector space. Both Hodge
indices are raised by d. For a map of type (d,d) from a polarizable source
we prove strictness with the corresponding shift in Hodge coniveau. This
gives a lift of every higher step if the image contains a given lower step.
It asserts no geometric existence of the map.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {w : ℤ}
variable {H : PureHodge V w}

/-- Tensoring by the Tate structure of type `(d,d)`. -/
def shift (H : PureHodge V w) (d : ℤ) : PureHodge V (w + 2 * d) where
  proj p := H.proj (p - d)
  decompose := by
    obtain ⟨s, hs⟩ := H.decompose
    refine ⟨s.image (fun p => p + d), fun z => ?_⟩
    rw [Finset.sum_image (fun a _ b _ he => add_right_cancel he)]
    simpa only [add_sub_cancel_right] using hs z
  proj_proj := by
    intro p q z
    simp only [H.proj_proj, sub_left_inj]
  conj_proj := by
    intro p z
    rw [H.conj_proj, show w + 2 * d - p - d = w - (p - d) by omega]

@[simp]
theorem shift_proj (H : PureHodge V w) (d p : ℤ) :
    (H.shift d).proj p = H.proj (p - d) := rfl

theorem shift_isSub_iff (H : PureHodge V w) (d : ℤ) (W : Submodule ℚ V) :
    (H.shift d).IsSub W ↔ H.IsSub W := by
  constructor
  · intro h p z hz
    simpa only [shift_proj, add_sub_cancel_right] using h (p + d) z hz
  · exact fun h p => h (p - d)

theorem shift_inBand_iff (H : PureHodge V w) (d c : ℤ) (W : Submodule ℚ V) :
    (H.shift d).InBand c W ↔ H.InBand (c - d) W := by
  constructor
  · intro h p hp z hz
    simpa only [shift_proj, add_sub_cancel_right] using h (p + d) (by omega) z hz
  · exact fun h p hp => h (p - d) (by omega)

@[simp]
theorem shift_coniveau (H : PureHodge V w) (d c : ℤ) :
    (H.shift d).coniveau c = H.coniveau (c - d) := by
  apply le_antisymm
  · exact le_coniveau ((H.shift_isSub_iff d _).mp ((H.shift d).isSub_coniveau c))
      ((H.shift_inBand_iff d c _).mp ((H.shift d).inBand_coniveau c))
  · exact le_coniveau ((H.shift_isSub_iff d _).mpr (H.isSub_coniveau (c - d)))
      ((H.shift_inBand_iff d c _).mpr (H.inBand_coniveau (c - d)))

theorem IsPolarization.shift {Q : LinearMap.BilinForm ℚ V} (hQ : H.IsPolarization Q) (d : ℤ) :
    (H.shift d).IsPolarization Q where
  symmetry := by
    intro x y
    have htwo : (-1 : ℚ) ^ (2 : ℤ) = 1 := by
      exact (zpow_natCast (-1 : ℚ) 2).trans neg_one_sq
    rw [hQ.symmetry, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, htwo,
      one_zpow, mul_one]
  adjoint := by
    intro p x y
    rw [shift_proj, shift_proj, hQ.adjoint, show w + 2 * d - p - d = w - (p - d) by omega]
  positive := by
    intro p z hp
    rw [show 2 * p - (w + 2 * d) = 2 * (p - d) - w by omega]
    exact hQ.positive (p - d) z hp

theorem Polarizable.shift (hH : H.Polarizable) (d : ℤ) : (H.shift d).Polarizable := by
  obtain ⟨Q, hQ⟩ := hH
  exact ⟨Q, hQ.shift d⟩

variable {d : ℤ} {K : PureHodge U (w + 2 * d)} {f : V →ₗ[ℚ] U}

/-- If the image is a Hodge substructure, it meets a given step in the image
of precisely the corresponding shifted step of the source. -/
theorem map_coniveau_shift (hf : (H.shift d).IsMorphism K f) (hH : H.Polarizable) (c : ℤ) :
    (H.coniveau (c - d)).map f = f.range ⊓ K.coniveau c := by
  rw [← H.shift_coniveau d c]
  exact hf.map_coniveau (hH.shift d) c

/-- A map covering one step lifts all higher steps of the Hodge coniveau
filtration, with the shift in codimension accounted for. -/
theorem lift_coniveau_of_le_range (hf : (H.shift d).IsMorphism K f) (hH : H.Polarizable)
    {a c : ℤ} (hcover : K.coniveau a ≤ f.range) (hac : a ≤ c) :
    (H.coniveau (c - d)).map f = K.coniveau c := by
  rw [map_coniveau_shift hf hH, inf_eq_right.mpr ((K.coniveau_antitone hac).trans hcover)]

end PureHodge

end TruthMines.Core.Geometry.Hodge
