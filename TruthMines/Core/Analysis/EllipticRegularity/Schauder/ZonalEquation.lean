/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalAmbientOperator
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.EuclideanResolvent

/-! # Exact conjugacy of the angular operator with the ambient operator -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Set InnerProductSpace
open scoped ContDiff Laplacian NNReal

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}

def ambientAngular (k ν : ℝ) (f : AngularAmbient i j → ℝ) (z : AngularAmbient i j) : ℝ :=
  k^2*‖z.fst‖^2*angularLapX f z+‖z.snd‖^2*angularLapY f z-ν*f z

private theorem angularLapX_add {f g : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    angularLapX (f+g) z = angularLapX f z+angularLapX g z := by
  simp only [angularLapX,iteratedFDeriv_add_apply hf hg,add_apply,Finset.sum_add_distrib]

private theorem angularLapY_add {f g : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    angularLapY (f+g) z = angularLapY f z+angularLapY g z := by
  simp only [angularLapY,iteratedFDeriv_add_apply hf hg,add_apply,Finset.sum_add_distrib]

private theorem angularLapX_smul {f : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) (c : ℝ) :
    angularLapX (c • f) z = c*angularLapX f z := by
  rw [angularLapX,angularLapX,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [iteratedFDeriv_const_smul_apply hf]
  rfl

private theorem angularLapY_smul {f : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) (c : ℝ) :
    angularLapY (c • f) z = c*angularLapY f z := by
  rw [angularLapY,angularLapY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [iteratedFDeriv_const_smul_apply hf]
  rfl

theorem ambientAngular_add (k ν : ℝ) {f g : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    ambientAngular k ν (f+g) z = ambientAngular k ν f z+ambientAngular k ν g z := by
  simp only [ambientAngular,angularLapX_add hf hg,angularLapY_add hf hg,Pi.add_apply]
  ring

theorem ambientAngular_smul (k ν c : ℝ) {f : AngularAmbient i j→ℝ} {z : AngularAmbient i j}
    (hf : ContDiffAt ℝ 2 f z) :
    ambientAngular k ν (c • f) z = c*ambientAngular k ν f z := by
  simp only [ambientAngular,angularLapX_smul hf c,angularLapY_smul hf c,Pi.smul_apply,smul_eq_mul]
  ring

/-- The weighted operator preserves the actual cosine polynomials and
coincides on their homogeneous extensions with the indicated true
Euclidean partial Laplacians. This includes the polar axes. -/
theorem zonalLift_operator (hα : 0 < α) (hα₁ : α ≤ 1) (k ν : ℝ)
    (u : EvenPeriodic2 (m+2) α) (hu : IsCosinePolynomial (u : ℝ × ℝ→ℝ)) :
    IsCosinePolynomial (weightedAngularOperator hα hα₁ i j k ν u : ℝ × ℝ→ℝ) ∧
    ∀ z : AngularAmbient i j, z.fst≠0→z.snd≠0→
      ambientAngular k ν (zonalLift u) z = zonalLift (weightedAngularOperator hα hα₁ i j k ν u) z := by
  let L := weightedAngularOperator (m := m) hα hα₁ i j k ν
  let p : (ℝ × ℝ→ℝ)→Prop := fun f=>IsCosinePolynomial f ∧ ∀ v : EvenPeriodic2 (m+2) α,
    (v : ℝ × ℝ→ℝ)=f →
    IsCosinePolynomial (L v : ℝ × ℝ→ℝ) ∧
    ∀ z : AngularAmbient i j, z.fst≠0→z.snd≠0→ambientAngular k ν (zonalLift v) z=zonalLift (L v) z
  have hp : p (u : ℝ × ℝ→ℝ) := by
    apply hu.induction
    · intro a b
      refine ⟨cosineMonomial_mem a b,?_⟩
      intro v hv
      have hv' : v=cosineMonomialHolder (m+2) α hα₁ a b :=
        EvenPeriodic2.ext fun z=>(congrFun hv z).trans (cosineMonomialHolder_apply _ _ _ _ _ z).symm
      let A := k^2*(a:ℝ)*((a:ℝ)-1)
      let B := (b:ℝ)*((b:ℝ)-1)
      let w := k^2*(a:ℝ)*((a:ℝ)+i)+(b:ℝ)*((b:ℝ)+j)+ν
      have hL : L v=A • cosineMonomialHolder m α hα₁ (a-2) b+
        B • cosineMonomialHolder m α hα₁ a (b-2)-w • cosineMonomialHolder m α hα₁ a b := by
        rw [hv']
        exact weightedAngularOperator_monomial hα hα₁ i j a b k ν
      have hm (a b : ℕ) : cosineMonomialHolder m α hα₁ a b ∈ nativeCosineSubmodule m α := by
        change IsCosinePolynomial (cosineMonomialHolder m α hα₁ a b : ℝ × ℝ→ℝ)
        rw [funext (cosineMonomialHolder_apply _ _ _ _ _)]
        exact cosineMonomial_mem a b
      have hpoly : L v ∈ nativeCosineSubmodule m α := by
        rw [hL]
        exact (nativeCosineSubmodule m α).sub_mem ((nativeCosineSubmodule m α).add_mem
          ((nativeCosineSubmodule m α).smul_mem A (hm _ _))
          ((nativeCosineSubmodule m α).smul_mem B (hm _ _)))
          ((nativeCosineSubmodule m α).smul_mem w (hm _ _))
      refine ⟨hpoly,?_⟩
      intro z hx hy
      rw [hv,hL,ambientAngular,show k^2*‖z.fst‖^2*angularLapX (zonalLift (cosineMonomial a b)) z =
        k^2*(‖z.fst‖^2*angularLapX (zonalLift (cosineMonomial a b)) z) by ring,
        angularLapX_monomial a b hx hy, angularLapY_monomial a b hx hy,zonalLift_monomial]
      dsimp only [zonalLift]
      simp only [EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
        cosineMonomialHolder_apply,cosineMonomial,zonalCos_arccos,A,B,w]
      ring
    · refine ⟨cosinePolynomialSpace.zero_mem,?_⟩
      intro v hv
      have hv' : v=0 := EvenPeriodic2.ext (fun z=>congrFun hv z)
      subst v
      rw [map_zero]
      refine ⟨cosinePolynomialSpace.zero_mem,?_⟩
      intro z hx hy
      rw [show (zonalLift (0 : EvenPeriodic2 (m+2) α) : AngularAmbient i j→ℝ) = 0 from rfl,
        show (zonalLift (0 : EvenPeriodic2 m α) : AngularAmbient i j→ℝ) = 0 from rfl]
      simp [ambientAngular,angularLapX,angularLapY]
    · intro f g hf hg
      refine ⟨cosinePolynomialSpace.add_mem hf.1 hg.1,?_⟩
      intro v hv
      obtain ⟨v₁,hv₁⟩ := hf.1.exists_holder (m+2) α hα₁
      obtain ⟨v₂,hv₂⟩ := hg.1.exists_holder (m+2) α hα₁
      obtain ⟨hL₁,he₁⟩ := hf.2 v₁ hv₁
      obtain ⟨hL₂,he₂⟩ := hg.2 v₂ hv₂
      have he : v=v₁+v₂ := by
        ext z
        rw [congrFun hv z,EvenPeriodic2.add_apply,congrFun hv₁ z,congrFun hv₂ z]
        rfl
      rw [he,map_add]
      refine ⟨(nativeCosineSubmodule m α).add_mem hL₁ hL₂,?_⟩
      intro z hx hy
      have h₁ : ContDiffAt ℝ 2 (zonalLift (v₁:ℝ × ℝ→ℝ)) z := by rw [hv₁]; exact (hf.1.zonal_smooth hx hy).of_le (by simp)
      have h₂ : ContDiffAt ℝ 2 (zonalLift (v₂:ℝ × ℝ→ℝ)) z := by rw [hv₂]; exact (hg.1.zonal_smooth hx hy).of_le (by simp)
      rw [show zonalLift ((v₁+v₂:EvenPeriodic2 (m+2) α):ℝ × ℝ→ℝ) =
        zonalLift v₁+zonalLift v₂ from funext (fun z=>EvenPeriodic2.add_apply _ _ _),
        ambientAngular_add k ν h₁ h₂,he₁ z hx hy,he₂ z hx hy]
      exact (EvenPeriodic2.add_apply _ _ _).symm
    · intro c f hf
      refine ⟨cosinePolynomialSpace.smul_mem c hf.1,?_⟩
      intro v hv
      obtain ⟨v₁,hv₁⟩ := hf.1.exists_holder (m+2) α hα₁
      obtain ⟨hL₁,he₁⟩ := hf.2 v₁ hv₁
      have he : v=c • v₁ := by
        ext z
        rw [congrFun hv z,EvenPeriodic2.smul_apply,congrFun hv₁ z]
        rfl
      rw [he,map_smul]
      refine ⟨(nativeCosineSubmodule m α).smul_mem c hL₁,?_⟩
      intro z hx hy
      have h₁ : ContDiffAt ℝ 2 (zonalLift (v₁:ℝ × ℝ→ℝ)) z := by rw [hv₁]; exact (hf.1.zonal_smooth hx hy).of_le (by simp)
      rw [show zonalLift ((c • v₁:EvenPeriodic2 (m+2) α):ℝ × ℝ→ℝ)=
        c • zonalLift v₁ from funext (fun z=>EvenPeriodic2.smul_apply _ _ _),
        ambientAngular_smul k ν c h₁,he₁ z hx hy]
      exact (EvenPeriodic2.smul_apply _ _ _).symm
  exact hp.2 u rfl

/-- Bounded partial Laplacians on the true ambient Hölder spaces. -/
def angularLapXCLM (i j : ℕ) :
    BoundedHolder (AngularAmbient i j) ℝ (m+2) α →L[ℝ] BoundedHolder (AngularAmbient i j) ℝ m α :=
  ∑ s,laplaceTerm (angularLeftBasis i j s)

def angularLapYCLM (i j : ℕ) :
    BoundedHolder (AngularAmbient i j) ℝ (m+2) α →L[ℝ] BoundedHolder (AngularAmbient i j) ℝ m α :=
  ∑ s,laplaceTerm (angularRightBasis i j s)

theorem angularLapXCLM_apply (u : BoundedHolder (AngularAmbient i j) ℝ (m+2) α) (z : AngularAmbient i j) :
    angularLapXCLM i j u z=angularLapX u z := by
  rw [angularLapXCLM,sum_apply,angularLapX]
  change BoundedHolder.evalCLM z (∑ s,laplaceTerm (angularLeftBasis i j s) u)=_
  rw [map_sum]
  simp only [BoundedHolder.evalCLM_apply,laplaceTerm_apply]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  funext a
  fin_cases a <;> rfl

theorem angularLapYCLM_apply (u : BoundedHolder (AngularAmbient i j) ℝ (m+2) α) (z : AngularAmbient i j) :
    angularLapYCLM i j u z=angularLapY u z := by
  rw [angularLapYCLM,sum_apply,angularLapY]
  change BoundedHolder.evalCLM z (∑ s,laplaceTerm (angularRightBasis i j s) u)=_
  rw [map_sum]
  simp only [BoundedHolder.evalCLM_apply,laplaceTerm_apply]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  funext a
  fin_cases a <;> rfl

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
