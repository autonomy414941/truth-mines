/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.EuclideanResolvent
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Bounds in the existing Hölder spaces

The pointwise form of the max norm at exponent one half permits repeated
product and multilinear estimates with constants uniform in derivative order.
No new function space is used: the estimates are transferred to the native
bounded Hölder space and its shifted Laplace isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped NNReal ContDiff Laplacian
open Set Filter
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

abbrev halfHolder : ℝ≥0 := 1/2

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The proof-local quantitative, order-zero form of the native bounded
Hölder condition, with exponent one half. This is a norm-bound predicate,
not a replacement for the native Hölder space. -/
def HBound (f : E → F) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ x, ‖f x‖ ≤ C) ∧
    ∀ x y, ‖f x-f y‖ ≤ C * dist x y ^ (halfHolder : ℝ)

namespace HBound
variable {f g : E → F} {C D : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mono (h : HBound f C) (hCD : C ≤ D) : HBound f D :=
  ⟨h.1.trans hCD, fun x => (h.2.1 x).trans hCD,
    fun x y => (h.2.2 x y).trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg dist_nonneg _))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem zero : HBound (fun _ : E => (0:F)) 0 := by
  simp [HBound]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem constant (v : F) : HBound (fun _ : E => v) ‖v‖ := by
  refine ⟨norm_nonneg _,fun _ => le_rfl,?_⟩
  intro x y
  simp [mul_nonneg (norm_nonneg v) (Real.rpow_nonneg dist_nonneg _)]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem add (hf : HBound f C) (hg : HBound g D) : HBound (fun x => f x+g x) (C+D) := by
  refine ⟨add_nonneg hf.1 hg.1, fun x => (norm_add_le _ _).trans (add_le_add (hf.2.1 x) (hg.2.1 x)),?_⟩
  intro x y
  rw [show f x+g x-(f y+g y)= (f x-f y)+(g x-g y) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (hf.2.2 x y) (hg.2.2 x y)).trans_eq (by ring))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem neg (hf : HBound f C) : HBound (fun x => -f x) C := by
  refine ⟨hf.1,fun x => by simpa using hf.2.1 x,?_⟩
  intro x y
  rw [show -f x - -f y= -(f x-f y) by abel,norm_neg]
  exact hf.2.2 x y

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem sub (hf : HBound f C) (hg : HBound g D) : HBound (fun x => f x-g x) (C+D) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [NormedSpace ℝ E] in
theorem const_smul (hf : HBound f C) (a : ℝ) : HBound (fun x => a • f x) (‖a‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.1,fun x => ?_,?_⟩
  · rw [norm_smul]
    gcongr
    exact hf.2.1 x
  · intro x y
    rw [← smul_sub,norm_smul,mul_assoc]
    gcongr
    exact hf.2.2 x y

omit [NormedSpace ℝ E] in
theorem map (L : F →L[ℝ] G) (hf : HBound f C) : HBound (fun x => L (f x)) (‖L‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.1,fun x => (L.le_opNorm _).trans ?_,?_⟩
  · gcongr
    exact hf.2.1 x
  · intro x y
    rw [← map_sub,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.2.2 x y) (norm_nonneg _))

omit [NormedSpace ℝ E] in
theorem smul {a : E → ℝ} {A : ℝ} (ha : HBound a A) (hf : HBound f C) :
    HBound (fun x => a x • f x) (2*A*C) := by
  have hA := ha.1
  have hC := hf.1
  refine ⟨by positivity,fun x => ?_,?_⟩
  · rw [norm_smul]
    exact (mul_le_mul (ha.2.1 x) (hf.2.1 x) (norm_nonneg _) ha.1).trans (by nlinarith [mul_nonneg ha.1 hf.1])
  · intro x y
    rw [show a x • f x-a y • f y = (a x-a y) • f x+a y • (f x-f y) by rw [sub_smul,smul_sub]; abel]
    calc
      _ ≤ ‖(a x-a y) • f x‖ + ‖a y • (f x-f y)‖ := norm_add_le _ _
      _ = ‖a x-a y‖*‖f x‖ + ‖a y‖*‖f x-f y‖ := by simp only [norm_smul]
      _ ≤ (A * dist x y ^ (halfHolder:ℝ))*C + A*(C*dist x y ^ (halfHolder:ℝ)) := by
        exact add_le_add (mul_le_mul (ha.2.2 x y) (hf.2.1 x) (norm_nonneg _) (by positivity))
          (mul_le_mul (ha.2.1 y) (hf.2.2 x y) (norm_nonneg _) ha.1)
      _ = _ := by ring

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem prodMk {v : E → G} (hf : HBound f C) (hv : HBound v D) :
    HBound (fun x => (f x,v x)) (max C D) := by
  refine ⟨hf.1.trans (le_max_left _ _),fun x => ?_,?_⟩
  · rw [Prod.norm_def]
    exact max_le_max (hf.2.1 x) (hv.2.1 x)
  · intro x y
    rw [Prod.norm_def]
    exact max_le ( (hf.2.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ((hv.2.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem sum {ι : Type*} (s : Finset ι) {v : ι → E → F} {b : ι → ℝ}
    (h : ∀ i∈s, HBound (v i) (b i)) : HBound (fun x => ∑ i∈s,v i x) (∑ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HBound.zero (E:=E) (F:=F))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NormedSpace ℝ E] in
/-- A multilinear field applied to several Hölder fields. The factor counts
one variation of the coefficient field and one variation of each argument. -/
theorem evalMulti {k : ℕ} {A : E → F [×k]→L[ℝ] G} {v : Fin k → E → F}
    {B : ℝ} {b : Fin k→ℝ} (hA : HBound A B) (hv : ∀ i, HBound (v i) (b i)) :
    HBound (fun x => A x (fun i => v i x)) (((k:ℝ)+1)*B*(∏ i,b i)) := by
  classical
  have hB := hA.1
  have hb : ∀ i, 0≤b i := fun i => (hv i).1
  have hp : 0≤∏ i,b i := Finset.prod_nonneg (fun i _ => hb i)
  refine ⟨by positivity,fun x => ?_,?_⟩
  · calc
      _ ≤ ‖A x‖ * ∏ i, ‖v i x‖ := (A x).le_opNorm _
      _ ≤ B * ∏ i,b i := mul_le_mul (hA.2.1 x)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hv i).2.1 x)) (by positivity) hA.1
      _ ≤ _ := by nlinarith [mul_nonneg hA.1 hp, mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hA.1 hp)]
  · intro x y
    let d := dist x y ^ (halfHolder:ℝ)
    have hd : 0≤d := Real.rpow_nonneg dist_nonneg _
    have hα : ‖(A x-A y) (fun i=>v i x)‖ ≤ B*d*(∏ i,b i) := by
      exact ((A x-A y).le_opNorm _).trans (mul_le_mul (hA.2.2 x y)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hv i).2.1 x)) (by positivity) (by positivity))
    have hsum : (∑ i:Fin k, ∏ j:Fin k, (if j=i then ‖v i x-v i y‖ else max ‖v j x‖ ‖v j y‖)) ≤ (k:ℝ)*((∏ j,b j)*d) := by
      calc
        _ ≤ ∑ i:Fin k, ∏ j:Fin k, if j=i then b j*d else b j := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.prod_le_prod₀
          · intro j _
            split <;> positivity
          · intro j _
            split_ifs with h
            · subst j
              exact (hv i).2.2 x y
            · exact max_le ((hv j).2.1 x) ((hv j).2.1 y)
        _ = ∑ _i:Fin k, (∏ j,b j)*d := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [ite_true]
          have he : ∏ j ∈ (Finset.univ.erase i), (if j=i then b j*d else b j) = ∏ j ∈ (Finset.univ.erase i), b j := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
          rw [he]
          ring
        _ = _ := by simp [nsmul_eq_mul]
    have hβ : ‖A y (fun i=>v i x)-A y (fun i=>v i y)‖ ≤ B*(k:ℝ)*((∏ i,b i)*d) := by
      have hh := (A y).norm_image_sub_le' (fun i=>v i x) (fun i=>v i y)
      exact hh.trans ((mul_le_mul (hA.2.1 y) hsum (by positivity) hA.1).trans_eq (by ring))
    rw [show A x (fun i=>v i x)-A y (fun i=>v i y) = (A x-A y) (fun i=>v i x)+(A y (fun i=>v i x)-A y (fun i=>v i y)) by simp]
    exact (norm_add_le _ _).trans ((add_le_add hα hβ).trans_eq (by dsimp [d]; ring))

omit [NormedSpace ℝ E] in
/-- Convert the pointwise bound into Mathlib's actual Hölder predicate. -/
theorem holderWith (hf : HBound f C) : HolderWith ⟨C,hf.1⟩ halfHolder f := by
  apply (holderWith_iff_differenceQuotient_le _ _ _).2
  intro z
  have hd : 0 < dist z.val.1 z.val.2 ^ (halfHolder : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  change ‖(dist z.val.1 z.val.2 ^ (halfHolder:ℝ))⁻¹ • (f z.val.1-f z.val.2)‖ ≤ C
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ hd).2 (hf.2.2 _ _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem ofHolder (hC : 0≤C) (hs : ∀x, ‖f x‖≤C) (hh : HolderWith ⟨C,hC⟩ halfHolder f) : HBound f C :=
  ⟨hC,hs,fun x y => by
    have h := hh.dist_le x y
    change dist (f x) (f y) ≤ C * dist x y ^ (halfHolder:ℝ) at h
    simpa only [dist_eq_norm] using h⟩

end HBound
end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
end
