module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.FirstJets
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.DescentCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Theta coordinate ratios with identity derivative
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge Graph Filter Metric
open scoped Topology

variable {d n : ℕ} {L : Submodule ℤ (Chart d)} [DiscreteTopology L]
variable (H : HermitianPolarization L)

def GoodChart {I : Type} (n : ℕ) (P : I → Chart d → ℂ) (a : Fin d → I) (o : I) : Prop :=
  P o 0 = 1 ∧ ∀ i, P (a i) 0 = 0 ∧
    HasFDerivAt (fun z => gauge H n z * P (a i) z) (ContinuousLinearMap.proj i : Chart d →L[ℂ] ℂ) 0

theorem with_chart (hL : Covered L) (hn : Large H n) (hd : Sharp H n) :
    ∃ (k : ℕ) (P : Fin k → Chart d → ℂ) (a : Fin d → Fin k) (o : Fin k),
      Full H n P ∧ GoodChart H n P a o := by
  have h (i : Fin d) : ∃ f ∈ peaks H n, f 0 = 0 ∧
      HasFDerivAt (fun z => gauge H n z * f z) (ContinuousLinearMap.proj i : Chart d →L[ℂ] ℂ) 0 := by
    have he : (LinearMap.proj i : Module.Dual ℂ (Chart d)) ∈ jets H n := by
      rw [all_jets H hd];exact Submodule.mem_top
    exact he
  choose f hf h₀ df using h
  have hne : peak H n 0 0 ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) (peak_diag H hn 0))
  let g := (peak H n 0 0)⁻¹ • peak H n 0
  have hg : g ∈ peaks H n := Submodule.smul_mem _ _ (peak_mem H _ _)
  obtain ⟨m,B,hB⟩ := exists_coordinates H hL hn.1
  let J := Option (Fin d ⊕ Fin m)
  let e := Fintype.equivFin J
  let F : J → Chart d → ℂ := fun j => Option.elim j g (Sum.elim f B)
  let P := F ∘ e.symm
  have he (j : J) : P (e j) = F j := congrArg F (e.symm_apply_apply j)
  refine ⟨_,P,fun i => e (some (.inl i)),e none,?_,?_,?_⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [he]
      rcases j with _|j
      · exact hg
      rcases j with i|i
      · exact hf i
      · exact hB.mem i
    · rw [← show _ = peaks H n from hB]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,he (some (.inr i))⟩
  · rw [he]
    exact inv_mul_cancel₀ hne
  · intro i
    rw [he]
    exact ⟨h₀ i,df i⟩

variable {H} {I A : Type} [Fintype I] [AddCommGroup A] {P : I → Chart d → ℂ}
variable {a : Fin d → I} {o : I} {π₀ : Chart d →+ A} {Q : Coordinates I A}

def liftCoords (H : HermitianPolarization L) (n : ℕ) (P : I → Chart d → ℂ)
    (i : I) (z : Chart d) := gauge H n z * P i z

omit [Fintype I] in
theorem GoodChart.strict (hc : GoodChart H n P a o) (hP : Full H n P) (hn : 0 < n) :
    HasStrictFDerivAt (fun z => affine a o (coord P z))
      (ContinuousLinearEquiv.refl ℂ (Chart d) : Chart d →L[ℂ] Chart d) 0 := by
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  let f := liftCoords H n P (a i)
  let g := liftCoords H n P o
  have e : f 0 = 0 := by simp [f,liftCoords,(hc.2 i).1]
  have h : g 0 = 1 := by simp [g,liftCoords,gauge,hc.1]
  have hf : AnalyticAt ℂ f 0 := hP.holomorphic hn _ _
  have hg : AnalyticAt ℂ g 0 := hP.holomorphic hn _ _
  have df : fderiv ℂ f 0 = (ContinuousLinearMap.proj i : Chart d →L[ℂ] ℂ) := (hc.2 i).2.fderiv
  have de := hf.hasStrictFDerivAt.mul ((hg.inv (by rw [h];exact one_ne_zero)).hasStrictFDerivAt)
  have he : (fun z => affine a o (coord P z) i) = f * g⁻¹ := by
    funext z
    rw [Pi.mul_apply,Pi.inv_apply,← div_eq_mul_inv]
    unfold f g liftCoords
    rw [mul_div_mul_left _ _ (gauge_ne H n z)]
    rfl
  rw [he]
  rw [Pi.inv_apply,e,h,df] at de
  convert de using 1
  apply ContinuousLinearMap.ext
  intro v
  change v i = (0:ℂ) * (fderiv ℂ g⁻¹ 0) v + (1:ℂ)⁻¹ * v i
  simp

theorem Models.projects (hm : Models P π₀ Q) (hP : Full H n P) (hn : 0 < n)
    (hc : GoodChart H n P a o) : Projects Q a o := by
  let f := fun x => affine a o (coord P x)
  have hs : {x | P o x ≠ 0} ∈ 𝓝 0 :=
    (continuous_section (peaks_le H hn (hP.mem o))).continuousAt.eventually_ne
      (by rw [hc.1];exact one_ne_zero)
  have ht : f '' {x | P o x ≠ 0} ∈ 𝓝 (f 0) := by
    rw [← (hc.strict hP hn).map_nhds_eq_of_equiv]
    exact image_mem_map hs
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨f 0,r,hr,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := he hy
  obtain ⟨c,hc,e⟩ := hm x
  refine ⟨π₀ x,?_,?_⟩
  · intro h
    apply hx
    change coord P x o = 0
    rw [e,Pi.smul_apply,h,smul_zero]
  · unfold f
    rw [e]
    funext i
    simp only [affine,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

end Theta

end

end TruthMines.MixedRamification
