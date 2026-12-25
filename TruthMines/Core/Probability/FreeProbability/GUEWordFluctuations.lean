/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUESecondOrderLimit
public import TruthMines.Core.Probability.FreeProbability.ClassicalCovariance
public import Mathlib.Order.Sigma

/-! # GUE second-order limiting distribution for arbitrary colored words

Explicit disjoint cyclic boundaries identify the generic connected trace
cumulant with the ordinary traces of any finite family of positive-length
words in independent GUE matrices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix IncidenceAlgebra MeasureTheory Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {β ι : Type*} [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

abbrev WordPositions (n : β→ℕ) := Σ b : β,Fin (n b)

scoped instance wordPositionsOrder (n : β→ℕ) : LinearOrder (WordPositions n) :=
  inferInstanceAs (LinearOrder (Σₗ b : β,Fin (n b)))
open scoped GaussianWick

def wordBoundaryPerm (n : β→ℕ) : Perm (WordPositions n) :=
  Equiv.sigmaCongrRight (fun b=>finRotate (n b))

def wordBoundaryLabel (n : β→ℕ) : WordPositions n→β := Sigma.fst

def wordBoundaryColor (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) : WordPositions n→ι := fun i=>c i.1 i.2

theorem wordBoundaryLabel_surj (n : β→ℕ) (hn : ∀ b,0<n b) :
    Function.Surjective (wordBoundaryLabel n) := fun b=>⟨⟨b,⟨0,hn b⟩⟩,rfl⟩

theorem wordBoundaryPerm_pow (n : β→ℕ) (b : β) (i : Fin (n b)) (k : ℕ) :
    ((wordBoundaryPerm n)^k) ⟨b,i⟩=⟨b,((finRotate (n b))^k) i⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    rfl

theorem wordBoundary_sameCycle (n : β→ℕ) (i j : WordPositions n) :
    wordBoundaryLabel n i=wordBoundaryLabel n j ↔ (wordBoundaryPerm n).SameCycle i j := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨d,j⟩
  constructor
  · intro h
    change b=d at h
    subst d
    have hc : (finRotate (n b)).SameCycle i j := by
      by_cases h₂ : 2≤n b
      · have H (k : Fin (n b)) : finRotate (n b) k≠k := by
          have hh : k∈(finRotate (n b)).support := by rw [support_finRotate_of_le h₂]; exact mem_univ _
          exact Equiv.Perm.mem_support.mp hh
        exact (isCycle_finRotate_of_le h₂).sameCycle (H i) (H j)
      · have he : i=j := Fin.ext (by have hi:=i.isLt; have hj:=j.isLt; omega)
        subst j
        exact Equiv.Perm.SameCycle.refl _ _
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    exact ⟨k,by rw [zpow_natCast,wordBoundaryPerm_pow,hk]⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    rw [wordBoundaryPerm_pow] at hk
    have he := congrArg (fun x : WordPositions n=>x.1) hk
    exact he

def wordFiberEquiv (n : β→ℕ) (b : β) : Fin (n b) ≃ fiberSet (wordBoundaryLabel n) {b} where
  toFun i := ⟨⟨b,i⟩,by simp [wordBoundaryLabel]⟩
  invFun i := Fin.cast (congrArg n (by simpa [wordBoundaryLabel] using i.property : i.val.1=b)) i.val.2
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨⟨d,i⟩,hi⟩
    have he : d=b := by simpa [wordBoundaryLabel] using hi
    subst d
    rfl

theorem wordFiberPerm (n : β→ℕ) (b : β) :
    (wordFiberEquiv n b).permCongr (finRotate (n b))=
      fiberPerm (wordBoundaryPerm n) (wordBoundaryLabel n) (fun _=>rfl) {b} := by
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := (wordFiberEquiv n b).surjective i
  apply Subtype.ext
  change ((wordFiberEquiv n b) (finRotate (n b) ((wordFiberEquiv n b).symm ((wordFiberEquiv n b) j)))).val=
    (wordBoundaryPerm n) ((wordFiberEquiv n b) j).val
  rw [Equiv.symm_apply_apply]
  rfl

theorem traceBoundaryRaw_word (n : β→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (N : ℕ) (b : β) (z : GUECoordinates ι N→ℂ) :
    traceBoundaryRaw N (wordBoundaryPerm n) (wordBoundaryLabel n) (fun _=>rfl) (wordBoundaryColor n c) b z=
      (List.ofFn (fun i=>gueMatrix N z (c b i))).prod.trace := by
  have h := permTrace_relabel (fun i : Fin (n b)=>gueMatrix N z (c b i)) (finRotate (n b)) (wordFiberEquiv n b)
  rw [wordFiberPerm] at h
  have he : (fun i : Fin (n b)=>gueMatrix N z (c b i))∘(wordFiberEquiv n b).symm =
      fun i : fiberSet (wordBoundaryLabel n) {b}=>gueMatrix N z (wordBoundaryColor n c i.val) := by
    funext i
    obtain ⟨j,rfl⟩ := (wordFiberEquiv n b).surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  rw [he] at h
  unfold traceBoundaryRaw
  rw [← h]
  have hperm (k : ℕ) (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hk : 0<k) :
      permTrace X (finRotate k)=(List.ofFn X).prod.trace := by
    cases k with
    | zero => omega
    | succ k => exact permTrace_finRotate k X
  exact hperm _ _ (hn b)

/-- The actual joint classical cumulant of ordinary (unnormalized) matrix
word traces on the adopted Gaussian ensemble. -/
def gueWordJointCumulant (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) (N : ℕ) : ℂ :=
  ∑ Q : Finpartition (univ : Finset β),mu ℂ Q ⊤ *
    ∏ B∈Q.parts,∫ z,∏ b∈B,(List.ofFn (fun i=>gueMatrix N z (c b i))).prod.trace
      ∂iidComplexGaussian (GUECoordinates ι N)

theorem gueWordJointCumulant_eq_boundary (n : β→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι) (N : ℕ) :
    gueWordJointCumulant n c N=
      traceBoundaryCumulant N (wordBoundaryPerm n) (wordBoundaryLabel n) (fun _=>rfl) (wordBoundaryColor n c) := by
  unfold gueWordJointCumulant traceBoundaryCumulant
  simp_rw [traceBoundaryRaw_word n hn c]

/-- Order two is the ordinary bilinear covariance of the two actual word
traces, without conjugating either argument. -/
theorem gueWordJointCumulant_two_covariance (n : Fin 2→ℕ) (hn : ∀ b,0<n b)
    (c : ∀ b,Fin (n b)→ι) (N : ℕ) :
    gueWordJointCumulant n c N =
      (∫ z, (List.ofFn (fun i=>gueMatrix N z (c 0 i))).prod.trace *
        (List.ofFn (fun i=>gueMatrix N z (c 1 i))).prod.trace
        ∂iidComplexGaussian (GUECoordinates ι N)) -
      (∫ z, (List.ofFn (fun i=>gueMatrix N z (c 0 i))).prod.trace
        ∂iidComplexGaussian (GUECoordinates ι N)) *
      (∫ z, (List.ofFn (fun i=>gueMatrix N z (c 1 i))).prod.trace
        ∂iidComplexGaussian (GUECoordinates ι N)) := by
  rw [gueWordJointCumulant_eq_boundary n hn c,
    traceBoundaryCumulant_eq_polynomial N (wordBoundaryPerm n) (wordBoundaryLabel n)
      (fun _=>rfl) (wordBoundaryColor n c),classicalCumulant_two]
  let p := traceBoundaryPolynomial N (wordBoundaryPerm n) (wordBoundaryLabel n)
    (fun _=>rfl) (wordBoundaryColor n c)
  have he (b : Fin 2) (z : GUECoordinates ι N→ℂ) :
      realize (p b) z=(List.ofFn (fun i=>gueMatrix N z (c b i))).prod.trace := by
    rw [show realize (p b) z=traceBoundaryRaw N (wordBoundaryPerm n) (wordBoundaryLabel n)
        (fun _=>rfl) (wordBoundaryColor n c) b z from traceBoundaryPolynomial_realize _ _ _ _ _ _ _,
      traceBoundaryRaw_word n hn c]
  change (∫ z,realize (p 0*p 1) z ∂iidComplexGaussian (GUECoordinates ι N)) -
    (∫ z,realize (p 0) z ∂iidComplexGaussian (GUECoordinates ι N)) *
    (∫ z,realize (p 1) z ∂iidComplexGaussian (GUECoordinates ι N)) = _
  have hm (z : GUECoordinates ι N→ℂ) : realize (p 0*p 1) z=realize (p 0) z*realize (p 1) z := by
    simp [realize]
  simp_rw [hm,he]

def coloredAnnularCount (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) : ℂ := by
  classical
  exact ∑ P : FullPairing (WordPositions n),if AnnularPlanar P (wordBoundaryPerm n) ∧
    colorRespect P (wordBoundaryColor n c) then 1 else 0

/-- The second classical trace cumulant tends to the number of color-respecting
connected genus-zero annular pairings, in the algebraic annular criterion. -/
theorem gueWordJointCumulant_second_limit (n : β→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (hcard : Fintype.card β=2) :
    Tendsto (fun N : ℕ=>gueWordJointCumulant n c (N+1)) atTop (𝓝 (coloredAnnularCount n c)) := by
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty (WordPositions n) := ⟨⟨Classical.choice inferInstance,⟨0,hn _⟩⟩⟩
  simp_rw [gueWordJointCumulant_eq_boundary n hn c]
  exact traceBoundaryCumulant_limit _ _ (wordBoundaryLabel_surj n hn) (wordBoundary_sameCycle n)
    (wordBoundaryColor n c) (by omega)

/-- Every joint classical cumulant of at least three ordinary positive-length
colored word traces vanishes in the large-size limit. -/
theorem gueWordJointCumulant_higher_vanish (n : β→ℕ) (hn : ∀ b,0<n b) (c : ∀ b,Fin (n b)→ι)
    (hcard : 2<Fintype.card β) :
    Tendsto (fun N : ℕ=>gueWordJointCumulant n c (N+1)) atTop (𝓝 0) := by
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty (WordPositions n) := ⟨⟨Classical.choice inferInstance,⟨0,hn _⟩⟩⟩
  simp_rw [gueWordJointCumulant_eq_boundary n hn c]
  exact traceBoundaryCumulant_higher_vanish _ _ (wordBoundaryLabel_surj n hn) (wordBoundary_sameCycle n)
    (wordBoundaryColor n c) hcard

end TruthMines.Core.Probability.GaussianWick
