module

public import TruthMines.Results.RingSpinMoments.PolarMetric
import Mathlib.Tactic.LinearCombination

/-! Divisibility needed for the real Cartesian components, including
the intersection of the axial and asymptotic limits. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma decay {p : Pol} (h : atT 0 p = 0) : 2*X ∣ p := by
  obtain ⟨u,hu⟩ := (X_dvd _).mpr h
  have he : IsUnit (2:R) := unit_at_zero (by norm_num [map_ofNat])
  have hn : IsUnit (2:Pol) := by simpa [map_ofNat] using he.map (C : R →+* Pol)
  obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp hn
  refine ⟨i*u,?_⟩
  rw [hu]
  linear_combination -X*u*hi

lemma twice_divisible {p v : Pol} (hv : atT 0 v = signed)
    (h : atT 0 p = 0) (hd : v ∣ p) :
    2*X*v ∣ p := by
  obtain ⟨u,rfl⟩ := hd
  rw [map_mul,hv] at h
  obtain ⟨m,rfl⟩ := decay (isLeftRegular_iff_right_eq_zero_of_mul.mp signed_regular.left _ h)
  exact ⟨m,by ring⟩

variable {r : RingData} (q : Profiles r)

/-- Coefficients of the two plane metrics, the two radial squares and
the radial cross term, with the common denominator removed. -/
structure Components (u : Radial q) where
  l : Pol
  h : Pol
  j : Pol
  k : Pol
  m : Pol
  circ₁ : L₁ q - den q = 2*X*l
  circ₂ : L₂ q - den q = 2*X*h
  rad₁ : rad q u.m - L₁ q = 2*X*w*j
  rad₂ : rad q u.n - L₂ q = 2*X*z*k
  mixed : rad q u.cross = 2*X*m

lemma components_exist (u : Radial q) : Nonempty (Components q u) := by
  obtain ⟨l,hl⟩ := decay (p := L₁ q - den q) (by rw [map_sub,flat₁,sub_self])
  obtain ⟨h,hh⟩ := decay (p := L₂ q - den q) (by rw [map_sub,flat₂,sub_self])
  obtain ⟨j,hj⟩ := twice_divisible (p := rad q u.m - L₁ q) w_center
    (by rw [map_sub,radial_flat u.mx,flat₁,sub_self])
    (by rw [w_dvd,map_sub,x_flat,sub_self])
  obtain ⟨k,hk⟩ := twice_divisible (p := rad q u.n - L₂ q) z_center
    (by rw [map_sub,radial_flat u.ny,flat₂,sub_self])
    (by rw [z_dvd,map_sub,y_flat,sub_self])
  obtain ⟨m,hm⟩ := decay (p := rad q u.cross) (by simp [rad,u.xy0])
  exact ⟨⟨l,h,j,k,m,hl,hh,hj,hk,hm⟩⟩

def origin : Pol →ₐ[ℝ] ℝ := atZero.comp (atT 0)

lemma H_ne : H r (-1:ℝ) (-1) ≠ 0 := by
  rw [H0]
  apply mul_ne_zero (nz r)
  exact pow_ne_zero 2 (right_ne_zero_of_mul (show 2*(1-r.l+r.nu) ≠ 0 from g0_ne r))

lemma den_ne : origin (den q) ≠ 0 := by
  have hv := g0_ne r
  have hc := c_ne r
  simp [origin,den,hh,ax,ay,g_neg_one,hv,hc,H_ne]

lemma denB_ne : origin (denB q) ≠ 0 := by
  have hl : lapse r (-1 : ℝ) (-1) ≠ 0 := by
    simp [lapse,r.l_pos.ne',nz]
  simp [origin,denB,g0_ne,c_ne,H_ne,hl]

end Chart

end TruthMines.Results.RingSpinMoments
