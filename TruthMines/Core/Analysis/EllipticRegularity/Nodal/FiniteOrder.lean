/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.ConductivityTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform leading expansion and finite-order nodal germs -/

@[expose] public noncomputable section
set_option autoImplicit false
open Metric Set Filter
open scoped Topology ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
variable {n : ℕ}

/-- On all unit directions, subtracting the first nonzero homogeneous
Taylor term leaves a remainder of order at least k+1. -/
theorem homogeneousTaylorTerm_uniform_remainder {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U) (k : ℕ)
    (hvan : ∀ j<k, iteratedFDeriv ℝ j u p = 0) :
    ∃ R > 0, ∃ C ≥ 0, ∀ r∈Icc (0:ℝ) R, ∀ w : UnitSphere n,
      |u (p+r • (w:E n)) - r^k*homogeneousTaylorTerm k u p w| ≤ C*r^(k+1) := by
  obtain ⟨V,hV,hVe⟩ := smooth_local_extension hU hp hu
  let W (x : E n) := V (p+x) - homogeneousTaylorTerm k u p x
  have hVs : ContDiff ℝ ∞ (fun y => V (p+y)) := hV.comp (contDiff_const.add contDiff_id)
  have hWs : ContDiff ℝ ∞ W := hVs.sub (homogeneousTaylorTerm_smooth k u p)
  have hWj : ∀ j≤k, iteratedFDeriv ℝ j W 0 = 0 := by
    intro j hj
    change iteratedFDeriv ℝ j ((fun x => V (p+x)) - homogeneousTaylorTerm k u p) 0 = 0
    rw [iteratedFDeriv_sub_apply (hVs.contDiffAt.of_le (by simp))
      ((homogeneousTaylorTerm_smooth k u p).contDiffAt.of_le (by simp))]
    rw [iteratedFDeriv_comp_add_left,add_zero,(hVe.iteratedFDeriv ℝ j).eq_of_nhds]
    by_cases hj' : j<k
    · rw [hvan j hj',homogeneousTaylorTerm_lower_jets k j u p hj',sub_zero]
    · have he : j=k := by omega
      subst j
      rw [homogeneousTaylorTerm_top_jet hU hu hp k,sub_self]
  obtain ⟨δ,hδ,hδeq⟩ := Metric.mem_nhds_iff.mp hVe
  let R := δ/2
  have hR : 0<R := by dsimp [R]; positivity
  obtain ⟨C,hC,hb⟩ := uniform_ray_power_upper_of_jets hWs hR k hWj
  refine ⟨R,hR,C,hC,fun r hr w => ?_⟩
  have hx : p+r • (w:E n) ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,unitSphere_norm,
      Real.norm_eq_abs,abs_of_nonneg hr.1,mul_one]
    dsimp [R] at hr
    linarith [hr.2]
  have he := hδeq hx
  have hh := hb r hr w
  change |V (p+r • (w:E n)) - homogeneousTaylorTerm k u p (r • (w:E n))| ≤ _ at hh
  rwa [he,homogeneousTaylorTerm_smul] at hh

/-- Quantitative transfer of a positive or negative angular margin to the
actual solution on every sufficiently short ray. The radius is uniform
over the entire set of unit directions with the chosen strict margin. -/
theorem homogeneousTaylorTerm_strict_sign {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U) (k : ℕ)
    (hvan : ∀ j<k, iteratedFDeriv ℝ j u p = 0) {c : ℝ}
    (hc : 0<c) :
    ∃ R > 0, ∀ r∈Ioo (0:ℝ) R, ∀ w : UnitSphere n, ∀ s : ℝ, |s|=1 →
      c ≤ s*homogeneousTaylorTerm k u p w → 0 < s*u (p+r • (w:E n)) := by
  obtain ⟨R,hR,C,hC,hb⟩ := homogeneousTaylorTerm_uniform_remainder hU hu hp k hvan
  let R' := min R (c/(2*(C+1)))
  have hden : 0<2*(C+1) := by positivity
  have hR' : 0<R' := lt_min hR (div_pos hc hden)
  refine ⟨R',hR',fun r hr w s hs hm => ?_⟩
  have hrR : r≤R := hr.2.le.trans (min_le_left _ _)
  have hrsmall : r < c/(2*(C+1)) := hr.2.trans_le (min_le_right _ _)
  have hsmall : C*r < c := by
    have he := (lt_div_iff₀ hden).mp hrsmall
    nlinarith [mul_nonneg hC hr.1.le]
  let e := u (p+r • (w:E n)) - r^k * homogeneousTaylorTerm k u p w
  have he : |e| ≤ C*r^(k+1) := hb r ⟨hr.1.le,hrR⟩ w
  have hsev : |s*e| ≤ C*r^(k+1) := by rwa [abs_mul,hs,one_mul]
  have hlo := (neg_le_neg hsev).trans (neg_abs_le (s*e))
  have hrpos : 0<r^k := pow_pos hr.1 _
  have hmul := mul_lt_mul_of_pos_left hsmall hrpos
  have hm' := mul_le_mul_of_nonneg_left hm hrpos.le
  rw [pow_succ] at hlo
  dsimp [e] at hlo
  nlinarith [hlo,hm',hmul]

/-- Every critical point of a nonconstant smooth scalar conductivity solution
has a finite first nonzero centered Taylor order at least two, with a
nonzero homogeneous harmonic leading term and uniform radial remainder. -/
theorem conductivity_critical_leading_harmonic {U : Set (E n)} (hn : 2≤n)
    (hU : IsOpen U) (hconn : IsPreconnected U) {a u : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0<a x) (hpde : ∀ x∈U, conductivityDiv a u x=0)
    {p : E n} (hp : p∈U) (hcrit : fderiv ℝ u p = 0)
    (hnc : ∃ q∈U, u q ≠ u p) :
    ∃ k : ℕ, 2≤k ∧
      (∀ j<k, iteratedFDeriv ℝ j (fun x => u x-u p) p = 0) ∧
      iteratedFDeriv ℝ k (fun x => u x-u p) p ≠ 0 ∧
      homogeneousTaylorTerm k (fun x => u x-u p) p ≠ 0 ∧
      Laplacian.laplacian (homogeneousTaylorTerm k (fun x => u x-u p) p) = 0 ∧
      (∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ P.IsHomogeneous k ∧
        ∀ v : E n, MvPolynomial.eval (fun i => v i) P =
          homogeneousTaylorTerm k (fun x => u x-u p) p v) ∧
      (∃ R>0, ∃ C≥0, ∀ r∈Icc (0:ℝ) R, ∀ w : UnitSphere n,
        |u (p+r • (w:E n))-u p - r^k*homogeneousTaylorTerm k (fun x => u x-u p) p w| ≤
          C*r^(k+1)) := by
  classical
  let v : E n → ℝ := fun x => u x-u p
  have hvs : ContDiffOn ℝ ∞ v U := hu.sub contDiffOn_const
  have he : ∃ j : ℕ, iteratedFDeriv ℝ j v p ≠ 0 :=
    conductivity_finite_order hn hU hconn ha hu hpos hpde hp hnc
  let k := Nat.find he
  have hk : iteratedFDeriv ℝ k v p ≠ 0 := Nat.find_spec he
  have hvan : ∀ j<k, iteratedFDeriv ℝ j v p = 0 := by
    intro j hj
    by_contra hne
    exact (Nat.not_le_of_gt hj) (Nat.find_min' he hne)
  have hz : iteratedFDeriv ℝ 0 v p = 0 := by ext w; simp [v,iteratedFDeriv_zero_apply]
  have ho : iteratedFDeriv ℝ 1 v p = 0 := by
    ext w
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ (fun x => u x-u p) p (w 0)=0
    rw [fderiv_sub_const,hcrit]
    rfl
  have hk2 : 2≤k := by
    by_contra! h
    interval_cases k
    · exact hk hz
    · exact hk ho
  have hnon := homogeneousTaylorTerm_nonzero hU hvs hp k hk
  have hdiv : ∀ x∈U, conductivityDiv a v x=0 := by
    intro x hx
    unfold v
    rw [conductivityDiv_sub_const]
    exact hpde x hx
  have hharm : Laplacian.laplacian (homogeneousTaylorTerm k v p) = 0 := by
    have h := conductivity_homogeneousTaylorTerm_harmonic hU ha hvs hp (hpos p hp) hdiv (k-2)
    have heq : k-2+2=k := by omega
    rw [heq] at h
    exact h hvan
  obtain ⟨P,hP,hPe⟩ := homogeneousTaylorTerm_polynomial k v p
  have hPne : P ≠ 0 := by
    intro h
    apply hnon
    funext w
    rw [← hPe,h]
    simp
  exact ⟨k,hk2,hvan,hk,hnon,hharm,⟨P,hPne,hP,hPe⟩,
    homogeneousTaylorTerm_uniform_remainder hU hvs hp k hvan⟩

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
