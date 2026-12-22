import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

open groupCohomology

set_option autoImplicit false
noncomputable section

namespace CasselsH2DescentCochainScratch

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The native degree-two coboundary formula. -/
abbrev delta (b : G → A) (p : G × G) : A :=
  p.1 • b p.2 - b (p.1 * p.2) + b p.1

theorem delta_isCocycle (b : G → A) : IsCocycle₂ (delta b) := by
  intro g h j
  simp only [delta,smul_add,smul_sub,mul_smul,mul_assoc]
  abel

/-- Subtracting a native coboundary preserves the native 2-cocycle condition. -/
theorem sub_delta_isCocycle (c : G × G → A) (hc : IsCocycle₂ c) (b : G → A) :
    IsCocycle₂ (c - delta b) := by
  intro g h j
  change (c (g*h,j) - delta b (g*h,j)) + (c (g,h) - delta b (g,h)) =
    g • (c (h,j) - delta b (h,j)) + (c (g,h*j) - delta b (g,h*j))
  calc
    _ = (c (g*h,j) + c (g,h)) - (delta b (g*h,j) + delta b (g,h)) := by abel
    _ = (g • c (h,j) + c (g,h*j)) - (g • delta b (h,j) + delta b (g,h*j)) := by
      rw [hc g h j,delta_isCocycle b g h j]
    _ = _ := by rw [smul_sub]; abel

section Normal

variable (N : Subgroup G) [N.Normal]

/-- The commutation defect for the lift of r across the split subgroup. -/
def defect (c : G × G → A) (r : G) (x : N) : A :=
  c (r,r⁻¹ * x.val * r) - c (x.val,r)

private theorem invConj_mul (r x y : G) :
    r⁻¹ * (x * y) * r = (r⁻¹ * x * r) * (r⁻¹ * y * r) := by group

/-- After restricting a degree-two cocycle to zero on the normal subgroup,
the commutation defect is a genuine degree-one cocycle on that subgroup. -/
theorem defect_isCocycle (c : G × G → A) (hc : IsCocycle₂ c)
    (hN : ∀ x y : N, c (x.val,y.val) = 0) (r : G) : IsCocycle₁ (defect N c r) := by
  intro x y
  let s := r⁻¹ * x.val * r
  let t := r⁻¹ * y.val * r
  have hs : s ∈ N := by simpa only [s,inv_inv] using ‹N.Normal›.conj_mem x.val x.prop r⁻¹
  have ht : t ∈ N := by simpa only [t,inv_inv] using ‹N.Normal›.conj_mem y.val y.prop r⁻¹
  have hst : s * t = r⁻¹ * (x.val * y.val) * r := (invConj_mul r x.val y.val).symm
  have hrs : r * s = x.val * r := by dsimp [s]; group
  have hrt : r * t = y.val * r := by dsimp [t]; group
  have h₁ := hc r s t
  rw [hN ⟨s,hs⟩ ⟨t,ht⟩,smul_zero,zero_add,hrs] at h₁
  have h₂ := hc x.val r t
  rw [hrt] at h₂
  have h₃ := hc x.val y.val r
  rw [hN x y,add_zero] at h₃
  change c (r,r⁻¹*(x.val*y.val)*r) - c (x.val*y.val,r) =
    x.val • (c (r,t) - c (y.val,r)) + (c (r,s) - c (x.val,r))
  rw [← hst,← h₁,h₃,smul_sub]
  calc
    _ = (c (x.val*r,t) + c (x.val,r)) + c (r,s) -
          (x.val • c (y.val,r) + c (x.val,y.val*r)) - c (x.val,r) := by abel
    _ = _ := by rw [h₂]; abel

end Normal

#print axioms delta_isCocycle
#print axioms sub_delta_isCocycle
#print axioms defect_isCocycle

end CasselsH2DescentCochainScratch
