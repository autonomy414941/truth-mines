module

public import TruthMines.Results.FewDistances.ThreeDistance64.PentadSource

/-! # Reuse of the six-equilateral split and the fixed affine relation -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open TruthMines.FewDistances.LargeRatio.SWSixGeometry
  (affineMoment six_equilateral_parallel_partition)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A six-point equilateral family has a binary affine form with three
points at each level, and we may prescribe one mark on level one. -/
theorem six_binary_levels (R : Fin 6 → E) (hdim : Module.finrank ℝ E = 3)
    {r : ℝ} (hr : 0 < r)
    (heq : ∀ i j,i≠j → ‖R i-R j‖=r) (l : Fin 6) :
    ∃ S : Finset (Fin 6), S.card=3 ∧ l ∈ S ∧ ∃ f : E →ₗ[ℝ] ℝ, ∃ b : ℝ,
      ∀ i, f (R i)+b=if i∈S then 1 else 0 := by
  classical
  let A (i : Fin 6) := (r⁻¹ : ℝ) • R i
  have hu (i j : Fin 6) (hij : i≠j) : ‖A i-A j‖=1 := by
    change ‖(r⁻¹:ℝ) • R i-(r⁻¹:ℝ) • R j‖=1
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),heq i j hij,
      inv_mul_cancel₀ hr.ne']
  obtain ⟨S,hS,f₀,b,hf₀⟩ := six_equilateral_parallel_partition hdim A hu
  let f : E →ₗ[ℝ] ℝ := (r⁻¹ : ℝ) • f₀
  have hf (i : Fin 6) : f (R i)+b=if i∈S then 1 else 0 := by
    simpa [f,A,map_smul,smul_eq_mul] using hf₀ i
  by_cases hl : l ∈ S
  · exact ⟨S,hS,hl,f,b,hf⟩
  · have hC : Sᶜ.card=3 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    refine ⟨Sᶜ,hC,Finset.mem_compl.mpr hl,-f,1-b,?_⟩
    intro i
    have hi := hf i
    by_cases hiS : i∈S <;> simp [hiS] at hi ⊢ <;> linarith

/-- The fixed foreign five in dimension three have a nonzero affine
relation, all of whose coefficients are nonzero when every four
of the five are affinely independent. -/
theorem fixed_five_nonvanishing_affine_relation (A : Fin 5 → E)
    (hdim : Module.finrank ℝ E=3)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => A (j.succAbove i))) :
    ∃ w : Fin 5 → ℝ, (∑ i,w i)=0 ∧ (∑ i,w i • A i)=0 ∧ ∀ i,w i≠0 := by
  classical
  let M := affineMoment A
  have hNI : ¬Function.Injective M := by
    intro hI
    have h₁ : Module.finrank ℝ M.range = 5 := by
      rw [LinearMap.finrank_range_of_inj hI,Module.finrank_fin_fun]
    have h₂ : Module.finrank ℝ (ℝ × E)=4 := by
      rw [Module.finrank_prod,Module.finrank_self,hdim]
    have hle := Submodule.finrank_le M.range
    rw [h₁,h₂] at hle
    omega
  unfold Function.Injective at hNI
  push Not at hNI
  obtain ⟨x,y,hxy,hne⟩ := hNI
  let w := x-y
  have hMw : M w=0 := by rw [show w=x-y from rfl,map_sub,hxy,sub_self]
  have hMw' : ((∑ i,w i),(∑ i,w i • A i))=((0:ℝ),(0:E)) := hMw
  have hm : (∑ i,w i)=0 := congrArg Prod.fst hMw'
  have hw : (∑ i,w i • A i)=0 := congrArg Prod.snd hMw'
  have hnon : ∃ i,w i≠0 := by
    by_contra! hn
    exact hne (funext (fun i => sub_eq_zero.mp (hn i)))
  refine ⟨w,hm,hw,?_⟩
  intro j hj
  have hm' : ∑ i : Fin 4, w (j.succAbove i)=0 := by
    have he := hm
    rw [Fin.sum_univ_succAbove _ j] at he
    simpa [hj] using he
  have hw' : ∑ i : Fin 4, w (j.succAbove i) • A (j.succAbove i)=0 := by
    have he := hw
    rw [Fin.sum_univ_succAbove _ j] at he
    simpa [hj] using he
  have hrest (i : Fin 4) : w (j.succAbove i)=0 :=
    (hind j).eq_zero_of_sum_eq_zero hm' hw' i (Finset.mem_univ i)
  have hA : ∑ i, |w i|=0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [hj,hrest]
  obtain ⟨i,hi⟩ := hnon
  have hle : |w i| ≤ ∑ j, |w j| := Finset.single_le_sum (f := fun k : Fin 5 => |w k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  rw [hA] at hle
  exact hi (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

end TruthMines.FewDistances.ThreeDistance64
