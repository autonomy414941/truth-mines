/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalWords
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalBlocking

/-!
# Actual doubled periodic lattice and dyadic unitary background

The even-cell description is explicitly equivalent to the existing
periodic torus `Site4D (2*K)`. The real interpolation is the same
multilinear stencil with half-edge coefficients as the rational
cochain map, acting on the actual skew-adjoint Lie algebra matrices.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

variable (K : Fin 4 → ℕ) [∀ i,NeZero (K i)]

def doubledSize (K : Fin 4 → ℕ) : Fin 4 → ℕ := fun i=>2*K i

instance (i : Fin 4) : NeZero (doubledSize K i) :=
  ⟨by unfold doubledSize; exact Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩

def fineSiteMap (p : Site4D K × Vertex) : Site4D (doubledSize K) :=
  fun i => (2*(p.1 i).val+(binaryCode p.2 i).val : ℕ)

theorem fineSiteMap_val (p : Site4D K × Vertex) (i : Fin 4) :
    (fineSiteMap K p i).val=2*(p.1 i).val+(binaryCode p.2 i).val := by
  apply ZMod.val_natCast_of_lt
  have h0 := ZMod.val_lt (p.1 i)
  have h1 := (binaryCode p.2 i).isLt
  unfold doubledSize
  omega

def fineSiteInv (x : Site4D (doubledSize K)) : Site4D K × Vertex :=
  (fun i=>(((x i).val/2 : ℕ):ZMod (K i)),binaryEquiv.symm (fun i=>⟨(x i).val%2,by omega⟩))

theorem fineSiteInv_map (p : Site4D K × Vertex) :
    fineSiteInv K (fineSiteMap K p)=p := by
  apply Prod.ext
  · funext i
    change (((fineSiteMap K p i).val/2 : ℕ):ZMod (K i))=p.1 i
    rw [fineSiteMap_val]
    have h : (2*(p.1 i).val+(binaryCode p.2 i).val)/2=(p.1 i).val := by
      have hb := (binaryCode p.2 i).isLt
      omega
    rw [h,ZMod.natCast_zmod_val]
  · apply binaryCode_injective
    change binaryEquiv (binaryEquiv.symm _) = binaryEquiv p.2
    rw [Equiv.apply_symm_apply]
    funext i
    apply Fin.ext
    change (fineSiteMap K p i).val%2=(binaryCode p.2 i).val
    rw [fineSiteMap_val]
    have h := (binaryCode p.2 i).isLt
    omega

theorem fineSiteMap_inv (x : Site4D (doubledSize K)) :
    fineSiteMap K (fineSiteInv K x)=x := by
  funext i
  apply ZMod.val_injective
  rw [fineSiteMap_val]
  change 2*(((x i).val/2 : ℕ):ZMod (K i)).val +
    (binaryEquiv (binaryEquiv.symm (fun j=>⟨(x j).val%2,by omega⟩)) i).val=(x i).val
  rw [Equiv.apply_symm_apply]
  have hx : (x i).val < 2*K i := ZMod.val_lt (x i)
  have hlt : (x i).val/2<K i := by omega
  rw [ZMod.val_natCast_of_lt hlt]
  change 2*((x i).val/2)+(x i).val%2=(x i).val
  omega

/-- An actual bijection between the doubled torus and its coarse cells
with their sixteen binary vertices. -/
def fineSiteEquiv : (Site4D K × Vertex) ≃ Site4D (doubledSize K) where
  toFun := fineSiteMap K
  invFun := fineSiteInv K
  left_inv := fineSiteInv_map K
  right_inv := fineSiteMap_inv K

def fineLinkEquiv : FineLink K ≃ Link4D (doubledSize K) :=
  (Equiv.prodAssoc (Site4D K) Vertex Axis).symm.trans
    (Equiv.prodCongr (fineSiteEquiv K) (Equiv.refl Axis))

/-- Binary parity of a physical integer coordinate agrees with the
native ordered vertex numbering of the cell. -/
theorem binaryCode_fineParity (x : FinePoint) : binaryCode (fineParity x)=parity x := by
  let v := binaryEquiv.symm (parity x)
  have hv : binaryCode v=parity x := binaryEquiv.apply_symm_apply _
  have hm (i : Fin 4) : vertexPoint v i%2=x i%2 := by
    have he := congrArg Fin.val (congrFun hv i)
    by_cases h : vertexBit v i
    · simp [binaryCode,vertexPoint,parity,h] at he ⊢
      omega
    · simp [binaryCode,vertexPoint,parity,h] at he ⊢
      omega
  have he : fineParity (vertexPoint v)=fineParity x := by
    apply Fin.ext
    unfold fineParity
    simp_rw [hm]
  rw [fineParity_vertexPoint] at he
  rw [← he,hv]

/-- The physically addressed fine link is exactly translation by its
relative integer origin on the existing doubled torus. -/
theorem fineLinkEquiv_physicalEdge (c : Site4D K) (p : Occurrence) :
    fineLinkEquiv K (physicalEdge K c p) =
      ((fun i=>(((2*(c i).val : ℤ)+p.1 i : ℤ):ZMod (doubledSize K i))),p.2.1) := by
  apply Prod.ext
  · funext i
    change fineSiteMap K (c+coarseOffset K p.1,fineParity p.1) i = _
    unfold fineSiteMap
    rw [binaryCode_fineParity]
    have hpar : ((parity p.1 i).val:ℤ)=p.1 i%2 := by
      simp [parity]
      omega
    let n : ℕ := 2*((c+coarseOffset K p.1) i).val+(parity p.1 i).val
    change (n:ZMod (doubledSize K i))=
      (((2*(c i).val : ℤ)+p.1 i : ℤ):ZMod (doubledSize K i))
    have hn : (n:ZMod (doubledSize K i))=((n:ℤ):ZMod (doubledSize K i)) := by norm_cast
    rw [hn,ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hd : (K i : ℤ) ∣ ((c i).val+(p.1 i/2)-
        ((c+coarseOffset K p.1) i).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [coarseOffset,Pi.add_apply,Int.cast_add,ZMod.natCast_zmod_val]
    have he : 2*(c i).val+p.1 i-(n:ℤ) =
      2*((c i).val+(p.1 i/2)-((c+coarseOffset K p.1) i).val) := by
      dsimp [n]
      push_cast
      omega
    rw [he,doubledSize,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_dvd_mul_left 2 hd
  · rfl

section Background

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def bitOffset (δ : Bits) : Site4D K := fun i=>(δ i).val

def periodicBackground (A : CoarseLink K → Mat J) (e : FineLink K) : Mat J :=
  ∑ δ, (weight {e.2.2} (binaryCode e.2.1) δ : ℝ) •
    A (e.1+bitOffset K δ,e.2.2)

omit [∀ i,NeZero (K i)] [Nonempty J] in
theorem periodicBackground_bound (A : CoarseLink K → Mat J) (ε : ℝ)
    (h : ∀ e,‖A e‖≤ε) (e : FineLink K) :
    ‖periodicBackground K A e‖≤ε/2 := by
  have hs : (∑ δ,(weight {e.2.2} (binaryCode e.2.1) δ:ℝ))=1/2 := by
    have he := congrArg (fun q:ℚ => (q:ℝ)) (weight_sum {e.2.2} (binaryCode e.2.1))
    push_cast at he
    simpa using he
  unfold periodicBackground
  calc
    _ ≤ ∑ δ,‖(weight {e.2.2} (binaryCode e.2.1) δ:ℝ) •
        A (e.1+bitOffset K δ,e.2.2)‖ := norm_sum_le _ _
    _ ≤ ∑ δ,(weight {e.2.2} (binaryCode e.2.1) δ:ℝ)*ε := by
      apply Finset.sum_le_sum
      intro δ _
      have hn : (0:ℝ) ≤ (weight {e.2.2} (binaryCode e.2.1) δ:ℝ) := by
        exact_mod_cast weight_nonneg {e.2.2} (binaryCode e.2.1) δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (h _) hn
    _ = _ := by rw [← Finset.sum_mul,hs]; ring

omit [∀ i,NeZero (K i)] [Fintype J] [DecidableEq J] [Nonempty J] in
theorem periodicBackground_skew (A : CoarseLink K → Mat J)
    (h : ∀ e,A e ∈ skewAdjoint (Mat J)) (e : FineLink K) :
    periodicBackground K A e ∈ skewAdjoint (Mat J) := by
  simp only [skewAdjoint.mem_iff] at h ⊢
  unfold periodicBackground
  simp only [star_sum,star_smul,star_trivial,h,smul_neg,Finset.sum_neg_distrib]

/-- Actual unitary fine-link background, exponential of the dyadic
interpolation of the coarse skew-adjoint matrices. -/
def backgroundUnitary (A : CoarseLink K → Mat J)
    (h : ∀ e,A e ∈ skewAdjoint (Mat J)) (e : FineLink K) : unitary (Mat J) :=
  ⟨exp (periodicBackground K A e),by
    let _ : NormedAlgebra ℚ (Mat J) := .restrictScalars ℚ ℂ (Mat J)
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (periodicBackground_skew K A h e)⟩

omit [∀ i,NeZero (K i)] in
theorem backgroundUnitary_chord (A : CoarseLink K → Mat J)
    (h : ∀ e,A e ∈ skewAdjoint (Mat J)) (ε : ℝ) (hn : ∀ e,‖A e‖≤ε)
    (e : FineLink K) :
    ‖(backgroundUnitary K A h e:Mat J)-1‖≤ε/2 :=
  (norm_exp_skew_sub_one _ (periodicBackground_skew K A h e)).trans
    (periodicBackground_bound K A ε hn e)

end Background

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
