import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Set Filter
open scoped BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWSchwartzTensorOperation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem comp_jet_bound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (hL : ‖L‖ ≤ 1)
    (f : 𝓢(B,ℂ)) (n : ℕ) (x : A) :
    ‖iteratedFDeriv ℝ n ((f : B → ℂ) ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f := (f : B → ℂ)) f.smooth' x (i := n) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem norm_prod_pow (x : E×F) (k : ℕ) : ‖x‖^k ≤ ‖x.1‖^k+‖x.2‖^k := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- Tensoring a Schwartz function with a fixed Schwartz factor is
continuous for all polynomial weights and derivatives. The pointwise
operation is the existing outer test, not a separate tensor law. -/
def outerRightCLM (f : 𝓢(E,ℂ)) : 𝓢(F,ℂ) →L[ℂ] 𝓢(E×F,ℂ) :=
  SchwartzMap.mkCLM (fun g x => f x.1*g x.2)
    (fun g h x => by simp [mul_add])
    (fun a g x => by simp [smul_eq_mul, mul_left_comm])
    (fun g => (outerTest f g).smooth') <| by
  rintro ⟨k,n⟩
  let P := fun g : 𝓢(F,ℂ) => (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℂ F ℂ) g
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
  let pf := fun a b => SchwartzMap.seminorm ℂ a b f
  let A := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (pf k i + pf 0 i)
  use Finset.Iic (k,n), A, by dsimp [A,pf]; positivity
  intro g x
  have hD := norm_iteratedFDeriv_mul_le (f := (f : E→ℂ) ∘ L) (g := (g : F→ℂ) ∘ R)
    (f.smooth'.comp L.contDiff) (g.smooth'.comp R.contDiff) x (n := n) (by simp)
  change ‖x‖^k * ‖iteratedFDeriv ℝ n
    (((f : E→ℂ) ∘ L) * ((g : F→ℂ) ∘ R)) x‖ ≤ A*P g
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
  simp only [A, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let df := ‖iteratedFDeriv ℝ i f x.1‖
  let dg := ‖iteratedFDeriv ℝ (n-i) g x.2‖
  have hf : ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ df :=
    comp_jet_bound L (ContinuousLinearMap.norm_fst_le _ _ _) f i x
  have hg : ‖iteratedFDeriv ℝ (n-i) (g ∘ R) x‖ ≤ dg :=
    comp_jet_bound R (ContinuousLinearMap.norm_snd_le _ _ _) g (n-i) x
  have hp₀ : SchwartzMap.seminorm ℂ 0 (n-i) g ≤ P g := by
    exact Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ F ℂ)
      (show (0,n-i) ∈ Finset.Iic (k,n) from Finset.mem_Iic.2 ⟨Nat.zero_le _, Nat.sub_le _ _⟩)) g
  have hpₖ : SchwartzMap.seminorm ℂ k (n-i) g ≤ P g := by
    exact Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ F ℂ)
      (show (k,n-i) ∈ Finset.Iic (k,n) from Finset.mem_Iic.2 ⟨le_rfl, Nat.sub_le _ _⟩)) g
  calc
    _ ≤ ‖x‖^k * ((n.choose i : ℝ)*(df*dg)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ ≤ (‖x.1‖^k+‖x.2‖^k) * ((n.choose i : ℝ)*(df*dg)) := by
      gcongr
      exact norm_prod_pow x k
    _ = (n.choose i : ℝ)*((‖x.1‖^k*df)*dg + df*(‖x.2‖^k*dg)) := by ring
    _ ≤ (n.choose i : ℝ)*(pf k i*P g + pf 0 i*P g) := by
      gcongr
      · exact SchwartzMap.le_seminorm ℂ k i f x.1
      · exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ g _ x.2).trans hp₀
      · exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f i x.1
      · exact (SchwartzMap.le_seminorm ℂ k (n-i) g x.2).trans hpₖ
    _ = _ := by ring

@[simp] theorem outerRightCLM_apply (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    outerRightCLM f g = outerTest f g := by ext x; rfl

def outerLeftCLM (g : 𝓢(F,ℂ)) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E×F,ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ E F)).comp
    (outerRightCLM g)

@[simp] theorem outerLeftCLM_apply (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    outerLeftCLM g f = outerTest f g := by
  ext x
  simp only [outerLeftCLM,ContinuousLinearMap.comp_apply,outerRightCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    ContinuousLinearEquiv.prodComm_apply]
  exact mul_comm _ _

#print axioms outerRightCLM
#print axioms outerLeftCLM_apply
end OSWSchwartzTensorOperation
