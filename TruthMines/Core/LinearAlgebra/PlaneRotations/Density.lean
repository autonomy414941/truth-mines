module

public import TruthMines.Core.LinearAlgebra.PlaneRotations.CircleDensity
public import TruthMines.Core.LinearAlgebra.PlaneRotations.Generation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense generation of the real special orthogonal group

An infinite-order circle element, placed in all coordinate planes,
generates a dense subgroup of SO(n) in every finite dimension. Both
the generated subgroup and its topological closure live in the genuine
native special orthogonal group.
-/

@[expose] public section

noncomputable section

open Matrix Metric Topology

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- Matrix multiplication and transpose inversion give the native
special orthogonal group its topological group structure. -/
instance instIsTopologicalGroupSO (n : ℕ) : IsTopologicalGroup (SO n) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun A : SO n ↦ star A.val)
    have h : (fun A : SO n ↦ star A.val) = fun A : SO n ↦ A.valᵀ := by
      funext A; simp [Matrix.star_eq_conjTranspose]
    rw [h]
    exact continuous_subtype_val.matrix_transpose

variable {n : ℕ}

/-- The standard circle embedded in an actual coordinate plane of SO(n). -/
def circlePlaneHom (i j : Fin n) (h : i ≠ j) : Circle →* SO n where
  toFun z := ⟨planeRotation i j (z : ℂ).re (z : ℂ).im, by
    apply planeRotation_mem_SO h
    have hc : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, z.norm_coe]
      norm_num
    simpa [Complex.normSq_apply, pow_two] using hc⟩
  map_one' := by
    apply Subtype.ext
    simpa using planeRotation_one_zero h
  map_mul' x y := by
    apply Subtype.ext
    change planeRotation i j ((x*y : Circle) : ℂ).re ((x*y : Circle) : ℂ).im =
      planeRotation i j (x : ℂ).re (x : ℂ).im *
        planeRotation i j (y : ℂ).re (y : ℂ).im
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    rw [planeRotation_mul h]
    congr 1; ring

theorem continuous_circlePlaneHom (i j : Fin n) (h : i ≠ j) :
    Continuous (circlePlaneHom i j h) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Circle ↦ planeRotation i j (z : ℂ).re (z : ℂ).im)
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  simp only [planeRotation]
  split_ifs <;> fun_prop

/-- Reversing the ordered indices of a plane gives the inverse
rotation. -/
theorem circlePlaneHom_swap {i j : Fin n} (h : i ≠ j) (z : Circle) :
    circlePlaneHom j i h.symm z = (circlePlaneHom i j h z)⁻¹ := by
  rw [← map_inv]
  apply Subtype.ext
  change planeRotation j i (z : ℂ).re (z : ℂ).im =
    planeRotation i j ((z⁻¹ : Circle) : ℂ).re ((z⁻¹ : Circle) : ℂ).im
  rw [planeRotation_swap h, Circle.coe_inv_eq_conj]
  rfl

/-- The coordinate plane circles together generate every element of SO(n). -/
theorem subgroup_eq_top_of_circlePlanes (H : Subgroup (SO n))
    (hH : ∀ i j : Fin n, ∀ h : i ≠ j, ∀ z : Circle, circlePlaneHom i j h z ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro A _
  let S : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
    H.toSubmonoid.map (Matrix.specialOrthogonalGroup (Fin n) ℝ).subtype
  have hS (i j : Fin n) (h : i ≠ j) (c s : ℝ) (hcs : c^2+s^2=1) :
      planeRotation i j c s ∈ S := by
    let w : ℂ := ⟨c,s⟩
    have hs : Complex.normSq w = 1 := by simpa [w, Complex.normSq_apply, pow_two] using hcs
    rw [Complex.normSq_eq_norm_sq] at hs
    have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    let z : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    exact ⟨circlePlaneHom i j h z, hH i j h z, rfl⟩
  obtain ⟨B, hB, he⟩ := SO_le_of_planeRotations S hS A.val A.property
  have hBA : B = A := Subtype.ext he
  exact hBA ▸ hB

/-- Copies of one circle element in all unordered coordinate planes,
using the increasing orientation. Reverse orientations are inverses. -/
def planeGenerators (z : Circle) : Set (SO n) :=
  {A | ∃ i j : Fin n, ∃ h : i < j, A = circlePlaneHom i j h.ne z}

def generatedPlaneGroup (z : Circle) : Subgroup (SO n) :=
  Subgroup.closure (planeGenerators z)

theorem generatedPlaneGroup_topologicalClosure (z : Circle)
    (hz : ∀ k : ℕ, 0 < k → z^k ≠ 1) :
    (generatedPlaneGroup (n := n) z).topologicalClosure = ⊤ := by
  apply subgroup_eq_top_of_circlePlanes
  intro i j h w
  let C : Set Circle := (circlePlaneHom i j h) ⁻¹'
    ((generatedPlaneGroup (n := n) z).topologicalClosure : Set (SO n))
  have hC : IsClosed C :=
    (Subgroup.isClosed_topologicalClosure _).preimage (continuous_circlePlaneHom i j h)
  have hgen : circlePlaneHom i j h z ∈ generatedPlaneGroup z := by
    by_cases hij : i < j
    · exact Subgroup.subset_closure ⟨i,j,hij,rfl⟩
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) h.symm
      have hg : circlePlaneHom j i h.symm z ∈ generatedPlaneGroup z :=
        Subgroup.subset_closure ⟨j,i,hji,rfl⟩
      rw [circlePlaneHom_swap h] at hg
      simpa only [inv_inv] using (generatedPlaneGroup (n := n) z).inv_mem hg
  have hsub : Set.range (fun k : ℤ ↦ z^k) ⊆ C := by
    rintro _ ⟨k,rfl⟩
    apply Subgroup.le_topologicalClosure
    rw [map_zpow]
    exact Subgroup.zpow_mem _ hgen k
  exact (hC.closure_subset_iff.mpr hsub) ((denseRange_circle_zpow_of_infinite_order z hz) w)

/-- The same conclusion in the topology of the actual native group. -/
theorem dense_generatedPlaneGroup (z : Circle)
    (hz : ∀ k : ℕ, 0 < k → z^k ≠ 1) :
    Dense (generatedPlaneGroup (n := n) z : Set (SO n)) := by
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
    generatedPlaneGroup_topologicalClosure z hz, Subgroup.coe_top]

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
