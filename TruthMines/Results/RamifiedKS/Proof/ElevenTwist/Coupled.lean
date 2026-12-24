module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Axes

/-!
# Solving the coupled equations on the overlaps

The linearization is triangular for any bounded projection, even
though the exterior variables on the different overlaps are coupled.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {h g : Germ ι} {H G : Ends ι} {r : ℂ}

def couple (H G : Ends ι) (N : Loops ι →L[ℂ] Loops ι)
    (x : Loops ι × Loops ι) : Loops ι × Loops ι :=
  (x.1 + N (assemble H x - x.1), x.1*x.2 + N (assemble G x - x.1*x.2))

variable (N : Loops ι →L[ℂ] Loops ι) (a : Axes h g H G r)
include a

omit [Fintype ι] in
theorem coupled_zero : couple H G N (vector r,0) = (vector r,0) := by
  have e₁ : assemble H (vector r,0) = vector r := funext fun i => (a i).zero₁
  have e₂ : assemble G (vector r,0) = 0 := funext fun i => (a i).zero₂
  simp only [couple,e₁,e₂,mul_zero,sub_self,map_zero,add_zero]

theorem coupled_analytic : AnalyticAt ℂ (couple H G N) (vector r,0) := by
  have hh := assembled (fun i => (a i).left.1)
  have hg := assembled (fun i => (a i).right.1)
  have ht : AnalyticAt ℂ (fun z : Loops ι × Loops ι => z.1) (vector r,0) := analyticAt_fst
  have hd := ht.mul (analyticAt_snd (𝕜:=ℂ))
  exact (ht.add ((N.analyticAt _).comp (hh.sub ht))).prod
    (hd.add ((N.analyticAt _).comp (hg.sub hd)))

theorem coupled_derivative (x y : Loops ι) :
    fderiv ℂ (couple H G N) (vector r,0) (x,y) =
    (x+N (fderiv ℂ (assemble H) (vector r,0) (0,y)),vector r*y) := by
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ (Loops ι) (Loops ι))
      (vector r,0) := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ (Loops ι) (Loops ι))
      (vector r,0) := hasFDerivAt_snd
  have hd := ht.mul hy
  have hh := assembled (fun i => (a i).left.1)
  have hg := assembled (fun i => (a i).right.1)
  have h₁ := ht.add (N.hasFDerivAt.comp (vector r,0) (hh.differentiableAt.hasFDerivAt.sub ht))
  have h₂ := hd.add (N.hasFDerivAt.comp (vector r,0) (hg.differentiableAt.hasFDerivAt.sub hd))
  erw [(h₁.prodMk h₂).fderiv]
  simp [bottom_differential a,smul_eq_mul]
  rw [top_differential a x y]
  simp

theorem coupled_bijective (hr : r ≠ 0) :
    Function.Bijective (fderiv ℂ (couple H G N) (vector r,0)) := by
  obtain ⟨u,hu⟩ := unit_vector (ι:=ι) hr
  constructor
  · rintro ⟨x,y⟩ ⟨v,w⟩ he
    rw [coupled_derivative N a,coupled_derivative N a,Prod.mk.injEq] at he
    have h' := he.2
    rw [← hu] at h'
    have hb := u.mul_right_inj.mp h'
    subst w
    exact Prod.ext (add_right_cancel he.1) rfl
  · rintro ⟨x,w⟩
    let y := (↑(u⁻¹) : Loops ι)*w
    refine ⟨(x-N (fderiv ℂ (assemble H) (vector r,0) (0,y)),y),?_⟩
    rw [coupled_derivative N a,sub_add_cancel,← hu]
    simp [y]

theorem coupled_inverse (hr : r ≠ 0) :
    ∃ j : (Loops ι × Loops ι) → Loops ι × Loops ι,
      AnalyticAt ℂ j (vector r,0) ∧ j (vector r,0) = (vector r,0) ∧
      ∀ᶠ z in 𝓝 (vector r,0), couple H G N (j z) = z := by
  obtain ⟨j,hj,hl,hr'⟩ :=
    inverse_germ (coupled_analytic N a) (coupled_bijective N a hr)
  have hj₀ := hl.self_of_nhds
  rw [coupled_zero N a] at hj hj₀ hr'
  exact ⟨j,hj,hj₀,hr'⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
