/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.FiniteOrder
public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.PlanarModel
public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.AxialModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Actual local nodal sectors of smooth scalar conductivity solutions

These conclusions apply the classical leading Taylor polynomial and
angular models to the original solution, using the uniform remainder
rather than assuming the angular model itself is the solution.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

theorem planarRay_norm (t : ℝ) : ‖planarRay t‖=1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (planarRay t)
  simp [planarRay,stdBasis,PiLp.smul_apply,PiLp.add_apply,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at h
  rcases h with h|h
  · exact h
  · change ‖planarRay t‖ = -1 at h
    linarith [norm_nonneg (planarRay t)]

theorem axialMeridian_norm (t : ℝ) : ‖axialMeridian t‖=1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (axialMeridian t)
  simp [axialMeridian,stdBasis,PiLp.smul_apply,PiLp.add_apply,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] at h
  rcases h with h|h
  · exact h
  · change ‖axialMeridian t‖ = -1 at h
    linarith [norm_nonneg (axialMeridian t)]

private def planarUnit (t : ℝ) : UnitSphere 2 :=
  ⟨planarRay t,by simpa [Metric.mem_sphere,dist_zero_right] using planarRay_norm t⟩

private def meridianUnit (t : ℝ) : UnitSphere 3 :=
  ⟨axialMeridian t,by simpa [Metric.mem_sphere,dist_zero_right] using axialMeridian_norm t⟩

/-- At a nonconstant planar conductivity critical point there are the
full alternating rays of its finite leading order. The signs hold for
the original centered solution, uniformly for short positive radii. -/
theorem conductivity_critical_planar_sector_signs {U : Set (E 2)}
    (hU : IsOpen U) (hconn : IsPreconnected U) {a u : E 2→ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0<a x) (hpde : ∀ x∈U, conductivityDiv a u x=0)
    {p : E 2} (hp : p∈U) (hcrit : fderiv ℝ u p=0)
    (hnc : ∃ q∈U, u q≠u p) :
    ∃ k : ℕ, 2≤k ∧
      (∀ j<k, iteratedFDeriv ℝ j (fun x => u x-u p) p=0) ∧
      iteratedFDeriv ℝ k (fun x => u x-u p) p≠0 ∧
      ∃ θ C : ℝ, 0<C ∧
        (∀ j : ℕ, homogeneousTaylorTerm k (fun x => u x-u p) p
          (planarRay (θ+(j:ℝ)*Real.pi/(k:ℝ)))=(-1:ℝ)^j*C) ∧
        ∃ R>0, ∀ r∈Ioo (0:ℝ) R, ∀ j : ℕ,
          0<(-1:ℝ)^j*(u (p+r • planarRay (θ+(j:ℝ)*Real.pi/(k:ℝ)))-u p) := by
  obtain ⟨k,hk,hvan,hjet,hne,hLap,_,_⟩ :=
    conductivity_critical_leading_harmonic (n:=2) le_rfl hU hconn ha hu hpos hpde hp hcrit hnc
  let v : E 2→ℝ := fun x => u x-u p
  let P := homogeneousTaylorTerm k v p
  obtain ⟨θ,C,hC,hmodel⟩ := planar_harmonic_alternating_rays
    (homogeneousTaylorTerm_smooth k v p) k (by omega)
    (fun r x => homogeneousTaylorTerm_smul k v p x r) hLap hne
  obtain ⟨R,hR,hsign⟩ := homogeneousTaylorTerm_strict_sign hU (hu.sub contDiffOn_const)
    hp k hvan hC
  refine ⟨k,hk,hvan,hjet,θ,C,hC,hmodel,R,hR,fun r hr j => ?_⟩
  let w := planarUnit (θ+(j:ℝ)*Real.pi/(k:ℝ))
  have habs : |(-1:ℝ)^j|=1 := by simp [abs_pow]
  have hm : C ≤ (-1:ℝ)^j*P (w:E 2) := by
    change C ≤ (-1:ℝ)^j*P (planarRay (θ+(j:ℝ)*Real.pi/(k:ℝ)))
    unfold P
    rw [hmodel j,← mul_assoc,← mul_pow]
    norm_num
  exact hsign r hr w ((-1:ℝ)^j) habs hm

private theorem opposite_unit_rays {U : Set (E 3)} (hU : IsOpen U)
    {v : E 3→ℝ} (hv : ContDiffOn ℝ ∞ v U) {p : E 3} (hp : p∈U) (k : ℕ)
    (hvan : ∀ j<k, iteratedFDeriv ℝ j v p=0) (w₁ w₂ : UnitSphere 3)
    (hprod : homogeneousTaylorTerm k v p w₁*homogeneousTaylorTerm k v p w₂<0) :
    ∃ R>0, ∀ r∈Ioo (0:ℝ) R, v (p+r • (w₁:E 3))*v (p+r • (w₂:E 3))<0 := by
  let A := homogeneousTaylorTerm k v p w₁
  let B := homogeneousTaylorTerm k v p w₂
  change A*B<0 at hprod
  rcases mul_neg_iff.mp hprod with h|h
  · let c := min A (-B)
    have hc : 0<c := lt_min h.1 (by linarith [h.2])
    obtain ⟨R,hR,hr⟩ := homogeneousTaylorTerm_strict_sign hU hv hp k hvan hc
    refine ⟨R,hR,fun r hrs => ?_⟩
    have h1 := hr r hrs w₁ 1 (by norm_num)
      (by change c ≤ 1*A; rw [one_mul]; exact min_le_left _ _)
    have h2 := hr r hrs w₂ (-1) (by norm_num)
      (by change c ≤ (-1)*B; rw [neg_one_mul]; exact min_le_right _ _)
    simp only [one_mul] at h1
    exact mul_neg_of_pos_of_neg h1 (by linarith)
  · let c := min (-A) B
    have hc : 0<c := lt_min (by linarith [h.1]) h.2
    obtain ⟨R,hR,hr⟩ := homogeneousTaylorTerm_strict_sign hU hv hp k hvan hc
    refine ⟨R,hR,fun r hrs => ?_⟩
    have h1 := hr r hrs w₁ (-1) (by norm_num)
      (by change c ≤ (-1)*A; rw [neg_one_mul]; exact min_le_left _ _)
    have h2 := hr r hrs w₂ 1 (by norm_num)
      (by change c ≤ 1*B; rw [one_mul]; exact min_le_right _ _)
    simp only [one_mul] at h2
    exact mul_neg_of_neg_of_pos (by linarith) h2

/-- At a conductivity critical germ invariant under rotations about the line
through p parallel to the third coordinate axis, the first harmonic term
has k simple zeros on the open meridian. For each zero and each sufficiently
small positive angular offset e, the two corresponding rays of the actual
centered solution have opposite signs up to a radius depending on the zero
and e. No symmetry of the conductivity coefficient is assumed. -/
theorem conductivity_critical_axial_sector_signs {U : Set (E 3)}
    (hU : IsOpen U) (hconn : IsPreconnected U) {a u : E 3→ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0<a x) (hpde : ∀ x∈U, conductivityDiv a u x=0)
    {p : E 3} (hp : p∈U) (hcrit : fderiv ℝ u p=0)
    (hnc : ∃ q∈U, u q≠u p)
    (hrot : ∀ t, (fun v => u (p+axialRotation t v)) =ᶠ[𝓝 0] fun v => u (p+v)) :
    ∃ k : ℕ, 2≤k ∧
      (∀ j<k, iteratedFDeriv ℝ j (fun x => u x-u p) p=0) ∧
      iteratedFDeriv ℝ k (fun x => u x-u p) p≠0 ∧
      ∃ T : Finset ℝ, T.card=k ∧
        (∀ t∈T, t∈Ioo (0:ℝ) Real.pi ∧
          homogeneousTaylorTerm k (fun x => u x-u p) p (axialMeridian t)=0 ∧
          deriv (homogeneousTaylorTerm k (fun x => u x-u p) p ∘ axialMeridian) t≠0 ∧
          ∃ δ>0, ∀ e∈Ioo (0:ℝ) δ, ∃ R>0, ∀ r∈Ioo (0:ℝ) R,
            (u (p+r • axialMeridian (t-e))-u p)*
            (u (p+r • axialMeridian (t+e))-u p)<0) ∧
        ∀ t∈Ioo (0:ℝ) Real.pi,
          homogeneousTaylorTerm k (fun x => u x-u p) p (axialMeridian t)=0 ↔ t∈T := by
  obtain ⟨k,hk,hvan,hjet,hne,hLap,_,_⟩ :=
    conductivity_critical_leading_harmonic (n:=3) (by omega) hU hconn ha hu hpos hpde hp hcrit hnc
  let v : E 3→ℝ := fun x => u x-u p
  let P := homogeneousTaylorTerm k v p
  have hv : ContDiffOn ℝ ∞ v U := hu.sub contDiffOn_const
  have hr : ∀ t, (fun x => v (p+axialRotation t x)) =ᶠ[𝓝 0] fun x => v (p+x) := by
    intro t
    filter_upwards [hrot t] with x hx
    simp [v,hx]
  have hpRot := homogeneousTaylorTerm_axial_invariant hU hv hp k hr
  obtain ⟨T,hcard,hT,hzeros⟩ := axial_harmonic_nodal_rays
    (homogeneousTaylorTerm_smooth k v p) k
    (fun r x => homogeneousTaylorTerm_smul k v p x r) hLap hpRot hne
  refine ⟨k,hk,hvan,hjet,T,hcard,?_,hzeros⟩
  intro t ht
  obtain ⟨hti,hz,hd,δ,hδ,hs⟩ := hT t ht
  refine ⟨hti,hz,hd,δ,hδ,fun e he => ?_⟩
  exact opposite_unit_rays hU hv hp k hvan (meridianUnit (t-e)) (meridianUnit (t+e)) (hs e he)

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
