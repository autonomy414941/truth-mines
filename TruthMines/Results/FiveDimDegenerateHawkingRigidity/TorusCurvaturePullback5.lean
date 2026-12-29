/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFlatTensors5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTorusIntegrals5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace IKFive

abbrev Tensor13Field5 := Vec5→Fin 5→Fin 5→Fin 5→Fin 5→ℝ

/-- Genuine tensorial pullback of a type (1,3) tensor under an
orthogonal rotation. The contravariant factor is the inverse
rotation, which is the transpose of the forward rotation. -/
def torusPull13_5 (a b : ℝ) (F : Tensor13Field5) : Tensor13Field5 :=
  fun x i j k l=>∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,
    F (rotT2_5 a b x) p q r s*rotT2Matrix5 a b p i*rotT2Matrix5 a b q j*
      rotT2Matrix5 a b r k*rotT2Matrix5 a b s l

lemma rotT2Matrix5_zero : rotT2Matrix5 0 0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotT2Matrix5]

lemma rotT2Matrix5_add (a b c d : ℝ) :
    rotT2Matrix5 (a+c) (b+d)=rotT2Matrix5 a b*rotT2Matrix5 c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotT2Matrix5,Matrix.mul_apply,Fin.sum_univ_five,Real.cos_add,Real.sin_add] <;> ring


lemma mul_four_finite_sums5 (t : ℝ) (f₁ f₂ f₃ f₄ : Fin 5→ℝ) :
    t*(∑ i,f₁ i)*(∑ j,f₂ j)*(∑ k,f₃ k)*(∑ l,f₄ l)=
      ∑ i : Fin 5,∑ j : Fin 5,∑ k : Fin 5,∑ l : Fin 5,t*f₁ i*f₂ j*f₃ k*f₄ l := by
  rw [show t*(∑ i,f₁ i)=∑ i,t*f₁ i from by rw [Finset.mul_sum]]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [show t*f₁ i*(∑ j,f₂ j)=∑ j,t*f₁ i*f₂ j from by rw [Finset.mul_sum]]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [show t*f₁ i*f₂ j*(∑ k,f₃ k)=∑ k,t*f₁ i*f₂ j*f₃ k from by rw [Finset.mul_sum]]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [Finset.mul_sum]


lemma sum_swap_tensor_slots5 (F : Fin 5→Fin 5→Fin 5→Fin 5→Fin 5→Fin 5→Fin 5→Fin 5→ℝ) :
    (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d)=(∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5, F p q r s a b c d) := by
  calc
    (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) = (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ a : Fin 5,∑ s : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      refine Finset.sum_congr rfl fun r _=>?_
      exact Finset.sum_comm
    _ = (∑ p : Fin 5,∑ q : Fin 5,∑ a : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      exact Finset.sum_comm
    _ = (∑ p : Fin 5,∑ a : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun p _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ b : Fin 5,∑ s : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      refine Finset.sum_congr rfl fun r _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ b : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ p : Fin 5,∑ b : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ c : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ c : Fin 5,∑ s : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      refine Finset.sum_congr rfl fun r _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ c : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ p : Fin 5,∑ c : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ d : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ d : Fin 5,∑ s : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun c _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      refine Finset.sum_congr rfl fun r _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ d : Fin 5,∑ r : Fin 5,∑ s : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun c _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      refine Finset.sum_congr rfl fun q _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ p : Fin 5,∑ d : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun c _=>?_
      refine Finset.sum_congr rfl fun p _=>?_
      exact Finset.sum_comm
    _ = (∑ a : Fin 5,∑ b : Fin 5,∑ c : Fin 5,∑ d : Fin 5,∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5, F p q r s a b c d) := by
      refine Finset.sum_congr rfl fun a _=>?_
      refine Finset.sum_congr rfl fun b _=>?_
      refine Finset.sum_congr rfl fun c _=>?_
      exact Finset.sum_comm

lemma torusPull13_5_add (a b c d : ℝ) (F : Tensor13Field5) (x : Vec5) (i j k l : Fin 5) :
    torusPull13_5 (a+c) (b+d) F x i j k l=
      torusPull13_5 c d (torusPull13_5 a b F) x i j k l := by
  unfold torusPull13_5
  rw [rotT2_5_add,rotT2Matrix5_add]
  let A := rotT2Matrix5 a b
  let B := rotT2Matrix5 c d
  let T := F (rotT2_5 a b (rotT2_5 c d x))
  simp only [Matrix.mul_apply]
  have he : (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,
      T p q r s*(∑ pp : Fin 5,A p pp*B pp i)*(∑ qq : Fin 5,A q qq*B qq j)*
        (∑ rr : Fin 5,A r rr*B rr k)*(∑ ss : Fin 5,A s ss*B ss l))=
    ∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,∑ pp : Fin 5,∑ qq : Fin 5,∑ rr : Fin 5,∑ ss : Fin 5,
      T p q r s*(A p pp*B pp i)*(A q qq*B qq j)*(A r rr*B rr k)*(A s ss*B ss l) := by
    refine Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>
      Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun s _=>?_
    exact mul_four_finite_sums5 _ _ _ _ _
  change (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,
      T p q r s*(∑ pp : Fin 5,A p pp*B pp i)*(∑ qq : Fin 5,A q qq*B qq j)*
        (∑ rr : Fin 5,A r rr*B rr k)*(∑ ss : Fin 5,A s ss*B ss l))=
    ∑ pp : Fin 5,∑ qq : Fin 5,∑ rr : Fin 5,∑ ss : Fin 5,
      (∑ p : Fin 5,∑ q : Fin 5,∑ r : Fin 5,∑ s : Fin 5,
        T p q r s*A p pp*A q qq*A r rr*A s ss)*B pp i*B qq j*B rr k*B ss l
  rw [he,sum_swap_tensor_slots5 (fun p q r s pp qq rr ss=>
    T p q r s*(A p pp*B pp i)*(A q qq*B qq j)*(A r rr*B rr k)*(A s ss*B ss l))]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun pp _=>Finset.sum_congr rfl fun qq _=>
    Finset.sum_congr rfl fun rr _=>Finset.sum_congr rfl fun ss _=>
    Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>
    Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun s _=>?_
  ring


lemma torusGen5_differential_skew (a b : ℝ) (x : Vec5) (i j : Fin 5) :
    pderiv5 i (fun z=>torusLinGen5 a b z j) x =
      -pderiv5 j (fun z=>torusLinGen5 a b z i) x := by
  have h₁ := congr_fun (congr_fun (pderiv5_torusLinComb_eq a b x) j) i
  have h₂ := congr_fun (congr_fun (pderiv5_torusLinComb_eq a b x) i) j
  change pderiv5 i (fun z=>torusLinGen5 a b z j) x=_ at h₁
  change pderiv5 j (fun z=>torusLinGen5 a b z i) x=_ at h₂
  rw [h₁,h₂]
  fin_cases i <;> fin_cases j <;> simp

/-- Differentiate the genuine tensorial pullback at the identity. The
upper index produces the minus sign by the skew rotation generator. -/
lemma hasDerivAt_torusPull13_5_zero
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    HasDerivAt (fun t=>torusPull13_5 (a*t) (b*t) F x i j k l)
      (lieDeriv13_5 (torusLinGen5 a b) F x i j k l) 0 := by
  let R := fun t : ℝ=>rotT2_5 (a*t) (b*t)
  let J := fun t : ℝ=>rotT2Matrix5 (a*t) (b*t)
  let Z := torusLinGen5 a b
  have hR0 : R 0 x=x := by simp [R,rotT2_5_zero]
  have hJ0 : J 0=1 := by simp [J,rotT2Matrix5_zero]
  have hvel : HasDerivAt (fun t=>R t x) (Z x) 0 :=
    hasDerivAt_vec5_of_coords fun p=>hasDerivAt_torusLinFlow5_zero a b x p
  have hdf (p q r s : Fin 5) :
      HasDerivAt (fun t=>F (R t x) p q r s)
        (∑ m : Fin 5,Z x m*pderiv5 m (fun z=>F z p q r s) x) 0 := by
    have hf : DifferentiableAt ℝ (fun z=>F z p q r s) (R 0 x) := by
      rw [hR0]; exact ((hF p q r s).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have h := hasDerivAt_comp_vec5 hf hvel
    rw [hR0] at h
    exact h
  have hJ (p q : Fin 5) :
      HasDerivAt (fun t=>J t p q) (pderiv5 q (fun z=>Z z p) x) 0 := by
    have h := hasDerivAt_jacobian_rotT2_5_zero a b x p q
    simp_rw [jacobianMat5_rotT2_5_eq_matrix] at h
    exact h
  have hs := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun p _=>
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun q _=>
      HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun r _=>
        HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun s _=>
          ((((hdf p q r s).mul (hJ p i)).mul (hJ q j)).mul (hJ r k)).mul (hJ s l)
  change HasDerivAt (fun t=>torusPull13_5 (a*t) (b*t) F x i j k l) _ 0 at hs
  refine hs.congr_deriv ?_
  simp only [Pi.mul_apply,hR0,hJ0,add_mul,Finset.sum_add_distrib]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero]
  -- Collapse identity contractions before applying skewness.
  simp [lieDeriv13_5]
  change _= (∑ m : Fin 5,Z x m*pderiv5 m (fun z=>F z i j k l) x)-
    (∑ m : Fin 5,F x m j k l*pderiv5 m (fun z=>Z z i) x)+
    (∑ m : Fin 5,F x i m k l*pderiv5 j (fun z=>Z z m) x)+
    (∑ m : Fin 5,F x i j m l*pderiv5 k (fun z=>Z z m) x)+
    (∑ m : Fin 5,F x i j k m*pderiv5 l (fun z=>Z z m) x)
  have hsk : ∑ m : Fin 5,F x m j k l*pderiv5 i (fun z=>Z z m) x=
      -(∑ m : Fin 5,F x m j k l*pderiv5 m (fun z=>Z z i) x) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _=>by rw [show pderiv5 i (fun z=>Z z m) x= -pderiv5 m (fun z=>Z z i) x from torusGen5_differential_skew a b x i m]; ring
  rw [hsk]
  ring


/-- The tangent action at any point of the genuine torus orbit is the
same tensorial pullback of the infinitesimal action. -/
lemma hasDerivAt_torusPull13_5_shift
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (a b c d : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    HasDerivAt (fun t=>torusPull13_5 (a*t+c) (b*t+d) F x i j k l)
      (torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l) 0 := by
  let y := rotT2_5 c d x
  have hy : y∈S.collarDomain5 := by
    change proj4 (rotT2_5 c d x)∈S.U_shell
    unfold rotT2_5
    rw [proj4_embed4_5]
    exact S.rot_invariant_shell _ _ hx
  let A := rotT2Matrix5 c d
  have h (p q r s : Fin 5) := hasDerivAt_torusPull13_5_zero hF a b hy p q r s
  have hs := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun p _=>
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun q _=>
      HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun r _=>
        HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun s _=>
          ((((h p q r s).mul_const (A p i)).mul_const (A q j)).mul_const (A r k)).mul_const (A s l)
  change HasDerivAt (fun t=>torusPull13_5 c d (torusPull13_5 (a*t) (b*t) F) x i j k l)
      (torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l) 0 at hs
  have he : (fun t=>torusPull13_5 (a*t+c) (b*t+d) F x i j k l)=
      (fun t=>torusPull13_5 c d (torusPull13_5 (a*t) (b*t) F) x i j k l) :=
    funext fun t=>torusPull13_5_add _ _ c d F x i j k l
  rw [he]
  exact hs

lemma torusPull13_5_periodic_left (F : Tensor13Field5) (a b : ℝ) (x : Vec5) (i j k l : Fin 5) :
    torusPull13_5 (a+2*Real.pi) b F x i j k l=torusPull13_5 a b F x i j k l := by
  unfold torusPull13_5
  have hR : rotT2_5 (a+2*Real.pi) b x=rotT2_5 a b x := by
    simp [rotT2_5,rotT2_4,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hJ : rotT2Matrix5 (a+2*Real.pi) b=rotT2Matrix5 a b := by
    simp [rotT2Matrix5,Real.cos_add_two_pi,Real.sin_add_two_pi]
  rw [hR,hJ]

lemma torusPull13_5_periodic_right (F : Tensor13Field5) (a b : ℝ) (x : Vec5) (i j k l : Fin 5) :
    torusPull13_5 a (b+2*Real.pi) F x i j k l=torusPull13_5 a b F x i j k l := by
  unfold torusPull13_5
  have hR : rotT2_5 a (b+2*Real.pi) x=rotT2_5 a b x := by
    simp [rotT2_5,rotT2_4,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hJ : rotT2Matrix5 a (b+2*Real.pi)=rotT2Matrix5 a b := by
    simp [rotT2Matrix5,Real.cos_add_two_pi,Real.sin_add_two_pi]
  rw [hR,hJ]



end IKFive
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
