module

public import TruthMines.Results.SphericalPoints.OrbitCount
public import TruthMines.Results.SphericalPoints.Periodic

/-!
# Real and congruence conditions for a chart
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {s : Signature} {e : Equation} {u : ℤ × ℤ} {X : ℝ}

def scaleDown (u : ℤ × ℤ) (X : ℝ) : ℝ × ℝ := ((u.1 : ℝ)/X, (u.2 : ℝ)/X)

namespace Chart

variable (f : Chart s e)

def region (u : ℝ × ℝ) : Prop :=
  (∀ i, 0 < coords s (f.over ℝ) u i) ∧ height s e (coords s (f.over ℝ) u) ≤ 1

lemma zero_out : ¬ f.region 0 := by
  intro h
  have hh := h.1 .a
  change 0 < hom (s.n .a) (f.over ℝ .a) (0,0) at hh
  rw [hom_axis, zero_pow (s.npos _).ne', zero_mul] at hh
  exact lt_irrefl _ hh

lemma region_iff (hX : 0 < X) :
    f.region (scaleDown u X) ↔
      (∀ i, 0 < coords s (f.over ℝ) (liftVec ℝ u) i) ∧ f.H u ≤ X^s.m := by
  have ht : scaleDown u X = (X⁻¹*(liftVec ℝ u).1, X⁻¹*(liftVec ℝ u).2) := by
    simp [scaleDown, liftVec, div_eq_mul_inv, mul_comm]
  rw [region, ht, height_smul, abs_of_pos (inv_pos.mpr hX), inv_pow,
    inv_mul_le_iff₀ (pow_pos hX _), mul_one]
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [coords, hom_smul, mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr hX) _)]
  rfl

def classes : Finset f.Class := by
  classical
  exact univ.filter (fun z : f.Class => f.Allowed z)

lemma mem_classes {z : f.Class} : z ∈ f.classes ↔ f.Allowed z := by
  classical
  simp [classes]

end Chart

namespace Small

variable (f : Small s e)

lemma point_iff (hX : 0 < X) :
    u ∈ f.points X ↔ IsCoprime u.1 u.2 ∧ f.val.Allowed (f.val.residue u) ∧
      f.val.region (scaleDown u X) := by
  rw [f.mem_points hX, f.val.region_iff hX]
  constructor
  · rintro ⟨x,hx,hu⟩
    have hh := mem_solutions.mp hx
    refine ⟨hu.primitive,⟨u,x,rfl,hu,hh.primitive⟩,fun i => ?_,?_⟩
    · rw [hu.real]
      exact Int.cast_pos.mpr (hh.pos i)
    · rw [Chart.H, funext hu.real]
      exact hh.bound
  · rintro ⟨hp,hc,hn,hh⟩
    obtain ⟨x,hu,hx⟩ := hc.lift hp
    refine ⟨x,mem_solutions.mpr ⟨fun i => ?_,hx,hu.relation,?_⟩,hu⟩
    · exact Int.cast_pos.mp ((hu.real i) ▸ hn i : (0 : ℝ) < x i)
    · rw [Chart.H, funext hu.real] at hh
      exact hh

end Small

end SphericalPoints
