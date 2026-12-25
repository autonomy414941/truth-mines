/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ChowIntegralNewton

/-! # Homogeneity and degree-wise rational Chow Chern character -/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


/-- Endomorphisms whose value in dimension q depends only on dimension q+j. -/
private def weight (j : ℕ) : AddSubgroup (chernOperatorSubring s) where
  carrier := {v | ∀ (q : ℤ) (a b : fieldChowFamily s), a (q+j) = b (q+j) → v.val a q = v.val b q}
  zero_mem' := by intro q a b h; rfl
  add_mem' := by intro u v hu hv q a b h; exact congrArg₂ (·+·) (hu q a b h) (hv q a b h)
  neg_mem' := by intro u hu q a b h; exact congrArg Neg.neg (hu q a b h)

private theorem weight_one : (1 : chernOperatorSubring s) ∈ weight s 0 := by
  intro q a b h
  change a q=b q
  rwa [show q+((0:ℕ):ℤ)=q by omega] at h

private theorem weight_mul {i j : ℕ} {v w : chernOperatorSubring s}
    (hv : v ∈ weight s i) (hw : w ∈ weight s j) : v*w ∈ weight s (i+j) := by
  intro q a b h
  apply hv q _ _
  apply hw (q+i) _ _
  rw [show q+(i:ℤ)+(j:ℤ) = q+((i+j:ℕ):ℤ) by omega]
  exact h

private theorem weight_nat (n : ℕ) : (n : chernOperatorSubring s) ∈ weight s 0 := by
  simpa using (weight s 0).nsmul_mem (weight_one s) n

set_option synthInstance.maxHeartbeats 100000 in
private theorem weight_sign (n : ℕ) : (-1 : chernOperatorSubring s)^n ∈ weight s 0 := by
  induction n with
  | zero => simpa using weight_one s
  | succ n ih =>
    rw [pow_succ]
    exact weight_mul s (i:=0) (j:=0) ih ((weight s 0).neg_mem (weight_one s))

private theorem weight_chern (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (j : ℕ) :
    PowerSeries.coeff j (chernInSubring s E r h) ∈ weight s j := by
  intro q a b hab
  simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]
  let p := q+(j:ℤ)
  have ha := (chowChern_evaluate E s r h j p a).symm.trans
    ((congrArg (chowChern E s r h j p) hab).trans (chowChern_evaluate E s r h j p b))
  rwa [show p-(j:ℤ)=q from by dsimp [p]; omega] at ha

private theorem weight_inv (f : PowerSeries (chernOperatorSubring s))
    (hf : ∀ j, PowerSeries.coeff j f ∈ weight s j) (n : ℕ) :
    PowerSeries.coeff n (f.invOfUnit 1) ∈ weight s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with hn
    · subst n; exact weight_one s
    · simp only [inv_one,Units.val_one,neg_one_mul]
      apply (weight s n).neg_mem
      apply (weight s n).sum_mem
      intro x hx
      split_ifs with hx'
      · have e : x.1+x.2=n := Finset.mem_antidiagonal.mp hx
        rw [← e]
        exact weight_mul s (hf _) (ih _ hx')
      · exact (weight s n).zero_mem

private theorem weight_positive (f : PowerSeries (chernOperatorSubring s))
    (hf : ∀ j, PowerSeries.coeff j f ∈ weight s j) (n : ℕ) :
    ChowNewton.positive f n ∈ weight s (n+1) := by
  rw [ChowNewton.positive,ChowNewton.logarithmic,PowerSeries.coeff_mul]
  refine (show 0+(n+1)=n+1 from Nat.zero_add _ ) ▸ weight_mul s (i:=0) (j:=n+1) (weight_sign s n) ?_
  apply (weight s (n+1)).sum_mem
  intro x hx
  rw [PowerSeries.coeff_derivative]
  have hd : PowerSeries.coeff (x.1+1) f * ((x.1:chernOperatorSubring s)+1) ∈ weight s (x.1+1) := by
    rw [← Nat.cast_one (R:=chernOperatorSubring s),← Nat.cast_add]
    exact weight_mul s (i:=x.1+1) (j:=0) (hf _) (weight_nat s _)
  have e : (x.1+1)+x.2=n+1 := by have := Finset.mem_antidiagonal.mp hx; omega
  rw [← e]
  exact weight_mul s hd (weight_inv s f hf _)

theorem chowNewton_depends (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (n : ℕ)
    (q : ℤ) (a b : fieldChowFamily s) (e : a (q+n)=b (q+n)) :
    chowNewton s E r h n a q = chowNewton s E r h n b q := by
  cases n with
  | zero =>
    rw [show q+((0:ℕ):ℤ)=q by omega] at e
    change r • a q = r • b q
    rw [e]
  | succ n => exact weight_positive s _ (weight_chern s E r h) n q a b e

def chowNewtonAt (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) (p : ℤ) :
    fieldChow s p →+ fieldChow s (p-(i:ℤ)) :=
  letI := noetherianOverField s
  (Pi.evalAddMonoidHom _ _).comp ((chowNewton s E r h i).comp (Graded.single s p))

theorem chowNewtonAt_evaluate (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r)
    (i : ℕ) (p : ℤ) (a : fieldChowFamily s) :
    chowNewtonAt s E r h i p (a p) = chowNewton s E r h i a (p-(i:ℤ)) := by
  have := noetherianOverField s
  apply chowNewton_depends
  rw [show p-(i:ℤ)+i=p from by omega]
  exact Pi.single_eq_same p (a p)

/-- Construction on the ordinary rational Chow groups in each dimension, not
an identification of rationalization of an infinite product with its product of rationalizations. -/
def chowCharacterAt (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) (p : ℤ) :
    TensorProduct ℤ ℚ (fieldChow s p) →ₗ[ℚ] TensorProduct ℤ ℚ (fieldChow s (p-(i:ℤ))) :=
  (i.factorial : ℚ)⁻¹ • (chowNewtonAt s E r h i p).toIntLinearMap.baseChange ℚ

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
