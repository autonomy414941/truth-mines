module

public import TruthMines.Results.SphericalPoints.Normalize

/-!
# Reduction of rational charts

In a basis with shortest first vector, round the real shear to an
integer. The second vector is at least as long as the first, which
keeps the normalizing radius from growing too large.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation}

structure Reduction (s : Signature) where
  N : Normal s
  r : ℝ
  l : ℝ
  pos : 0 < r
  lower : 1 ≤ denom s * r
  near : |l| ≤ 1/2
  far : 1 ≤ height s N.e (coords s N.F (l,r⁻¹*r⁻¹))

def Reduction.forms (d : Reduction s) :=
  change s d.N.F (d.r,0) (d.l*d.r,d.r⁻¹)

lemma Reduction.second (N : Normal s) {r : ℝ} (hr : 0 < r) (l : ℝ) :
    height s N.e (coords s (change s N.F (r,0) (l*r,r⁻¹)) (0,1)) =
      r^s.m * height s N.e (coords s N.F (l,r⁻¹*r⁻¹)) := by
  rw [coords_act, act_right]
  simpa only [abs_of_pos hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm r l] using
    height_smul s N.e N.F (l,r⁻¹*r⁻¹) r

namespace Chart

variable (f : Chart s e)

lemma H_second : f.H (0,1) = height s e (coords s (f.over ℝ) (0,1)) := by
  simp [H, liftVec]

lemma round_basis (h : ∀ M : Frame, f.H (1,0) ≤ f.H M.v) :
    ∃ (M : Frame) (d : Reduction s), d.N.e = e ∧ (f.move M).over ℝ = d.forms := by
  obtain ⟨r, hr, h₀,he⟩ := f.radius
  obtain ⟨N,t,hN,hF⟩ := f.normalize hr he
  let a := -round t
  let l := t + (a : ℝ)
  let M := shear a
  have hn : |l| ≤ 1/2 := by simpa [l,a,sub_eq_add_neg] using abs_sub_round t
  have hm : (f.move M).over ℝ = change s N.F (r,0) (l*r,r⁻¹) := by
    rw [over_move, hF, triangular_undo s _ hr.ne' (a : ℝ) t, shear_u, shear_v]
  have hb : r^s.m ≤ (f.move M).H (0,1) := by
    rw [he, H_move, act_right]
    exact h M
  refine ⟨M, ⟨N,r,l,hr,h₀,hn,?_⟩, hN,hm⟩
  rw [H_second, hm, ← hN, Reduction.second N hr l] at hb
  exact le_of_mul_le_mul_left ((mul_one _).le.trans hb) (pow_pos hr _)

theorem reduce :
    ∃ (M : Frame) (d : Reduction s), d.N.e = e ∧ (f.move M).over ℝ = d.forms := by
  obtain ⟨M,hM⟩ := f.first
  have ht (P : Frame) : (f.move M).H (1,0) ≤ (f.move M).H P.v := by
    rw [H_move, H_move, act_left]
    exact hM (M.mul P).v (M.mul P).ne'
  obtain ⟨P,d,he,hd⟩ := (f.move M).round_basis ht
  rw [move_mul] at hd
  exact ⟨M.mul P,d,he,hd⟩

end Chart

end SphericalPoints
