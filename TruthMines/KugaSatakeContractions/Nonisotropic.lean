module

public import TruthMines.KugaSatakeContractions.QuadraticRoots

/-!
# Prescribing the two pairings of an auxiliary vector

Irreducibility gives two independent linear forms. Every fiber of their
joint map contains a nonisotropic vector: otherwise its direction would
be a totally isotropic subspace of codimension two.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {A : Module.End ℚ V}

namespace Quadratic

theorem no_eigenvalue (D : Quadratic A) {e : V} (he : e ≠ 0) (b : ℚ) :
    A e ≠ b • e := by
  intro h
  have hb := D.relation e
  rw [h, map_smul, h, smul_smul, ← add_smul, smul_smul] at hb
  have e' := (smul_left_injective ℚ he) hb
  apply D.nonsquare (D.t - 2 * b)
  linarith

theorem two_rows (D : Quadratic A) (hr : Function.Injective r.polarBilin)
    {e : V} (he : e ≠ 0) (p w : ℚ) :
    ∃ d, r.polarBilin (A e) d = p ∧ r.polarBilin e d = w := by
  have hw : ∃ u, r.polarBilin e u ≠ 0 := by
    by_contra! h
    apply he
    apply hr
    rw [map_zero]
    exact LinearMap.ext h
  obtain ⟨u, hu⟩ := hw
  let v := (r.polarBilin e u)⁻¹ • u
  have hv : r.polarBilin e v = 1 := by
    unfold v
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  let a := r.polarBilin (A e) v
  have ht : ∃ z, r.polarBilin (A e) z ≠ a * r.polarBilin e z := by
    by_contra! h
    apply D.no_eigenvalue he a
    apply hr
    rw [map_smul]
    exact LinearMap.ext h
  obtain ⟨z, hz⟩ := ht
  let y := z - r.polarBilin e z • v
  have hy : r.polarBilin e y = 0 := by
    unfold y
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  have hy' : r.polarBilin (A e) y ≠ 0 := by
    unfold y
    rw [map_sub, map_smul, smul_eq_mul, mul_comm]
    exact sub_ne_zero.mpr hz
  refine ⟨((p - w * a) / r.polarBilin (A e) y) • y + w • v, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ hy', sub_add_cancel]
  · rw [map_add, map_smul, map_smul, hy, hv, smul_zero, smul_eq_mul, mul_one, zero_add]

theorem nonisotropic_fiber [FiniteDimensional ℚ V] (hr : Function.Injective r.polarBilin)
    (hd : 6 ≤ Module.finrank ℚ V) (f g : V →ₗ[ℚ] ℚ)
    (hs : ∀ p w : ℚ, ∃ d, f d = p ∧ g d = w) (p w : ℚ) :
    ∃ d, r d ≠ 0 ∧ f d = p ∧ g d = w := by
  by_contra h
  have hz (d : V) (hf : f d = p) (hg : g d = w) : r d = 0 :=
    Classical.byContradiction fun e => h ⟨d, e, hf, hg⟩
  obtain ⟨d, hf, hg⟩ := hs p w
  have hzero (z : V) (hfz : f z = 0) (hgz : g z = 0) : r z = 0 := by
    have ht (a : ℚ) : r (d + a • z) = 0 :=
      hz _ (by simp [hf, hfz]) (by simp [hg, hgz])
    have h₁ := ht 1
    have h₂ := ht (-1)
    rw [one_smul, QuadraticMap.map_add r, hz d hf hg] at h₁
    rw [QuadraticMap.map_add r, hz d hf hg, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul] at h₂
    linarith
  obtain ⟨u, hfu, hgu⟩ := hs 1 0
  obtain ⟨v, hfv, hgv⟩ := hs 0 1
  let L : V →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
    (f.prod g).prod ((r.polarBilin u).prod (r.polarBilin v))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    change ((f z, g z), (r.polarBilin u z, r.polarBilin v z)) =
      ((0, 0), (0, 0)) at hz
    simp only [Prod.mk.injEq] at hz
    obtain ⟨⟨hfz, hgz⟩, hu, hv⟩ := hz
    have hu' : r.polarBilin z u = 0 := (QuadraticMap.polar_comm r z u).trans hu
    have hv' : r.polarBilin z v = 0 := (QuadraticMap.polar_comm r z v).trans hv
    apply hr
    rw [map_zero]
    apply LinearMap.ext
    intro x
    let y := x - f x • u - g x • v
    have hfy : f y = 0 := by simp [y, hfu, hfv]
    have hgy : g y = 0 := by simp [y, hgu, hgv]
    have hy : r.polarBilin z y = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        hzero (z + y) (by rw [map_add, hfz, hfy, add_zero])
          (by rw [map_add, hgz, hgy, add_zero]), hzero z hfz hgz, hzero y hfy hgy]
      simp
    change r.polarBilin z x = 0
    simpa only [y, map_sub, map_smul, hu', hv', smul_zero, sub_zero] using hy
  have le := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at le
  omega

theorem auxiliary [FiniteDimensional ℚ V] (D : Quadratic A) (hr : Function.Injective r.polarBilin)
    (hd : 6 ≤ Module.finrank ℚ V) {e : V} (he : e ≠ 0) (p w : ℚ) :
    ∃ d, r d ≠ 0 ∧ QuadraticMap.polar r (A e) d = p ∧ QuadraticMap.polar r e d = w :=
  nonisotropic_fiber hr hd _ _ (D.two_rows hr he) p w

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
