module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.FluxTransform
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.CenterDomination
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The high-temperature character expansion of the actual Z2 Wilson lattice

The existing counting partition function is expanded in the two characters
of Z2. Exact character orthogonality enforces the cubical closure constraint
on the complementary dual field.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux Ginibre

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The direct mod-two plaquette pairing. -/
noncomputable def faceDot (t u : Plaquette4D L → Bool) : Bool :=
  ∑ p : Plaquette4D L, t p*u p

theorem faceDot_add_left (t v u : Plaquette4D L → Bool) :
    faceDot (t+v) u = faceDot t u+faceDot v u := by
  simp [faceDot,add_mul,Finset.sum_add_distrib]

private theorem sign_add (a b : Bool) : sign (a+b)=sign a*sign b := sign_xor a b

private theorem sign_sum {A : Type*} (s : Finset A) (f : A → Bool) :
    sign (∑ a ∈ s, f a)=∏ a ∈ s, sign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,sign_add,ih]

/-- The genuine existing center partition, as a product of plaquette
Boltzmann factors on the raw link field. -/
theorem centerPartition_product (β : ℝ) (t : Plaquette4D L → Bool) :
    centerPartition β t =
      ∑ v : Link4D L → Bool, ∏ p : Plaquette4D L,
        Real.exp (β*sign (t p+boundarySign v p)) := by
  unfold centerPartition Ginibre.partition
  let e : (Link4D L → Bool) ≃ CenterConfig L := ⟨Multiplicative.ofAdd,Multiplicative.toAdd,
    fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp (fun g => Real.exp (∑ p : Plaquette4D L,
    Ginibre.twist t (fun _ => β) p * faceCharacter p g))]
  change (∑ v : Link4D L → Bool, Real.exp (∑ p : Plaquette4D L,
    Ginibre.twist t (fun _ => β) p * faceCharacter p (Multiplicative.ofAdd v))) = _
  simp_rw [Real.exp_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  change sign (t p)*β*sign (boundarySign v p) = β*sign (t p+boundarySign v p)
  rw [sign_add]
  ring

private theorem sum_bool_real (f : Bool → ℝ) : (∑ x : Bool, f x)=f false+f true := by
  rw [show (Finset.univ : Finset Bool)={false,true} by decide]
  simp

private theorem local_character_expansion (β q : ℝ) (hq : q=Real.tanh β) (b : Bool) :
    Real.exp (β*sign b) =
      Real.cosh β * ∑ s : Bool, (if s then q else 1) * sign (b*s) := by
  rw [sum_bool_real,hq,Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
  cases b
  · change Real.exp (β*1) = Real.cosh β * (1*1 + Real.sinh β/Real.cosh β*1)
    rw [mul_one,one_mul,mul_one,mul_add,mul_one,mul_div_cancel₀ _ hc,Real.cosh_add_sinh]
  · change Real.exp (β*(-1)) = Real.cosh β * (1*1 + Real.sinh β/Real.cosh β*(-1))
    have he : Real.exp (-β)=Real.cosh β-Real.sinh β := (Real.cosh_sub_sinh β).symm
    rw [show β*(-1) = -β by ring,he]
    field_simp
    ring

/-- The local high-temperature weight of an occupied plaquette. -/
def expansionWeight (q : ℝ) : Bool → ℝ := fun s => if s then q else 1

/-- Product of local high-temperature weights. -/
noncomputable def surfaceWeight (q : ℝ) (u : Plaquette4D L → Bool) : ℝ :=
  ∏ p : Plaquette4D L, expansionWeight q (u p)

theorem dualFace_surfaceWeight (q : ℝ) (u : Plaquette4D L → Bool) :
    surfaceWeight q (dualFaceEquiv u)=surfaceWeight q u :=
  dualFace_prod (expansionWeight q) u

private theorem product_character_expansion (β q : ℝ) (hq : q=Real.tanh β)
    (b : Plaquette4D L → Bool) :
    (∏ p : Plaquette4D L, Real.exp (β*sign (b p))) =
      (Real.cosh β)^(Fintype.card (Plaquette4D L)) *
        ∑ u : Plaquette4D L → Bool, surfaceWeight q u*sign (faceDot b u) := by
  classical
  simp_rw [local_character_expansion β q hq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  change (Real.cosh β)^Fintype.card (Plaquette4D L) *
    (∏ p : Plaquette4D L, ∑ s : Bool, expansionWeight q s*sign (b p*s)) = _
  rw [Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,← sign_sum]
  rfl

/-- Exact finite orthogonality of the link-character sum. -/
theorem boundary_character_sum (u : Plaquette4D L → Bool) :
    (∑ v : Link4D L → Bool, sign (faceDot (boundarySign v) u)) =
      if ∀ v : Link4D L → Bool, faceDot (boundarySign v) u=0
      then (2 : ℝ)^Fintype.card (Link4D L) else 0 := by
  classical
  by_cases h : ∀ v : Link4D L → Bool, faceDot (boundarySign v) u=0
  · simp [h,sign,Fintype.card_bool]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨w,hw⟩ := h
    have hw1 : faceDot (boundarySign w) u = true := by cases e : faceDot (boundarySign w) u <;> simp_all
    let E : (Link4D L → Bool) ≃ (Link4D L → Bool) := {
      toFun v := v+w
      invFun v := v+w
      left_inv v := by funext p; exact show (v p+w p)+w p=v p from by rw [add_assoc,BooleanRing.add_self,add_zero]
      right_inv v := by funext p; exact show (v p+w p)+w p=v p from by rw [add_assoc,BooleanRing.add_self,add_zero] }
    have e := E.sum_comp (fun v => sign (faceDot (boundarySign v) u))
    change (∑ v : Link4D L → Bool, sign (faceDot (boundarySign (v+w)) u)) =
      ∑ v : Link4D L → Bool, sign (faceDot (boundarySign v) u) at e
    simp_rw [boundary_add,faceDot_add_left,sign_add,hw1,sign_true,mul_neg_one,Finset.sum_neg_distrib] at e
    linarith

/-- The exact high-temperature expansion with all and only closed dual
face fields surviving. -/
theorem centerPartition_highTemperature (β q : ℝ) (hq : q=Real.tanh β)
    (t : Plaquette4D L → Bool) :
    centerPartition β t = (Real.cosh β)^Fintype.card (Plaquette4D L) *
      ((2 : ℝ)^Fintype.card (Link4D L) *
        ∑ u : ClosedFace L, surfaceWeight q u.1 * sign (cellPair (faceForm t) (faceForm u.1))) := by
  classical
  rw [centerPartition_product]
  simp_rw [product_character_expansion β q hq]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  have he : (∑ u : Plaquette4D L → Bool, ∑ v : Link4D L → Bool,
      surfaceWeight q u * sign (faceDot (t+boundarySign v) u)) =
    ∑ u : Plaquette4D L → Bool, surfaceWeight q u * sign (faceDot t u) *
      (∑ v : Link4D L → Bool, sign (faceDot (boundarySign v) u)) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [faceDot_add_left,sign_add]
    ring
  change (∑ u : Plaquette4D L → Bool, ∑ v : Link4D L → Bool,
    surfaceWeight q u * sign (faceDot (t+boundarySign v) u)) = _
  rw [he]
  simp_rw [boundary_character_sum]
  have hf : (∑ u : Plaquette4D L → Bool, surfaceWeight q u * sign (faceDot t u) *
      (if ∀ v : Link4D L → Bool, faceDot (boundarySign v) u=0
       then (2 : ℝ)^Fintype.card (Link4D L) else 0)) =
      (2 : ℝ)^Fintype.card (Link4D L) * ∑ u : Plaquette4D L → Bool,
        if delta (faceForm (dualFaceEquiv u))=0 then surfaceWeight q u * sign (faceDot t u) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have e : (∀ v : Link4D L → Bool, faceDot (boundarySign v) u=0) ↔
        delta (faceForm (dualFaceEquiv u))=0 := (dualFace_closed_iff u).symm
    by_cases h : delta (faceForm (dualFaceEquiv u))=0
    · rw [ite_eq_left h,ite_eq_left (e.mpr h)]
      ring
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (e.mp h')),mul_zero,mul_zero]
  rw [hf]
  congr 1
  have hd (u : Plaquette4D L → Bool) : faceDot t u =
      cellPair (faceForm t) (faceForm (dualFaceEquiv u)) := by
    rw [cellPair_face,faceForm_dualFace,dual_primalCells]
    apply Finset.sum_congr rfl
    intro p _
    rw [faceForm_plane]
    rfl
  have hs : (∑ u : Plaquette4D L → Bool,
        if delta (faceForm (dualFaceEquiv u))=0 then surfaceWeight q u * sign (faceDot t u) else 0) =
      ∑ u : Plaquette4D L → Bool, if delta (faceForm (dualFaceEquiv u))=0 then
        surfaceWeight q (dualFaceEquiv u)*sign (cellPair (faceForm t) (faceForm (dualFaceEquiv u))) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    rw [dualFace_surfaceWeight,hd]
  rw [hs, dualFaceEquiv.sum_comp (fun u : Plaquette4D L → Bool =>
    if delta (faceForm u)=0 then surfaceWeight q u*sign (cellPair (faceForm t) (faceForm u)) else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun u : Plaquette4D L → Bool => delta (faceForm u)=0))
    (fun u => by simp) (fun u => surfaceWeight q u * sign (cellPair (faceForm t) (faceForm u)))

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
