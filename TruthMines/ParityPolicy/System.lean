import TruthMines.ParityPolicy.Kernel

/-!
The explicit binary coefficient matrix. Its columns are obtained by
multiplying single monomials by the input polynomial matrix and taking
coefficients. The output window is large enough that no term is lost.
-/

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι]

def height (A : Matrix ι ι Poly) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (A i j).natDegree

theorem height_le {A : Matrix ι ι Poly} {H : ℕ} (h : ∀ i j, (A i j).natDegree ≤ H) :
    height A ≤ H :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

theorem entry_height (A : Matrix ι ι Poly) (i j : ι) : (A i j).natDegree ≤ height A :=
  le_trans (Finset.le_sup (f := fun j => (A i j).natDegree) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (A i j).natDegree)
      (Finset.mem_univ i))

def pack (ι : Type) (e : ℕ) : window ι e ≃ₗ[Bit] Bits (ι × Fin e) :=
  ((windowEquiv ι e).trans (LinearEquiv.piCongrRight fun _ => degreeLTEquiv Bit e)).trans
    (LinearEquiv.curry Bit Bit ι (Fin e)).symm

variable (A : Matrix ι ι Poly) (L : ℕ)

def multiply : window ι (L+1) →ₗ[Bit] window ι (height A + L + 1) :=
  LinearMap.codRestrict _ ((A.mulVecLin.restrictScalars Bit).comp (window ι (L+1)).subtype)
    fun x => mem_window_succ.mpr fun i => natDegree_sum_le_of_forall_le _ _
      (fun j _ => natDegree_mul_le.trans
        (Nat.add_le_add (entry_height A i j) (mem_window_succ.mp x.prop j)))

variable [DecidableEq ι]

def system : Matrix (ι × Fin (height A + L + 1)) (ι × Fin (L+1)) Bit :=
  LinearMap.toMatrix' <| (pack ι _).toLinearMap.comp
    ((multiply A L).comp (pack ι _).symm.toLinearMap)

theorem system_kernel (x : Bits (ι × Fin (L+1))) :
    x ∈ LinearMap.ker (system A L).mulVecLin ↔
      A *ᵥ ((pack ι (L+1)).symm x).val = 0 := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,system,LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.map_eq_zero_iff,
    LinearMap.comp_apply]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Turn any nullspace basis into the alphabet needed for the search. -/
def systemEquiv : LinearMap.ker (system A L).mulVecLin ≃ₗ[Bit] solutions A (L+1) where
  toFun x := ⟨((pack ι (L+1)).symm x.val).val,
    ((pack ι (L+1)).symm x.val).prop, (system_kernel A L x.val).mp x.prop⟩
  invFun v :=
    let w : window ι (L+1) := ⟨v.val,v.prop.1⟩
    ⟨pack ι _ w,(system_kernel A L _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact v.prop.2)⟩
  left_inv x := Subtype.ext ((pack ι _).apply_symm_apply x.val)
  right_inv v := Subtype.ext (congrArg (fun w : window ι (L+1) => w.val)
    ((pack ι _).symm_apply_apply ⟨v.val,v.prop.1⟩))
  map_add' x y := Subtype.ext (congrArg (fun w : window ι (L+1) => w.val) (map_add (pack ι _).symm x.val y.val))
  map_smul' c x := Subtype.ext (congrArg (fun w : window ι (L+1) => w.val) (map_smul (pack ι _).symm c x.val))

theorem system_rank :
    (system A L).rank = Fintype.card ι * (L+1) - finrank Bit (solutions A (L+1)) := by
  have he := (system A L).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,(systemEquiv A L).finrank_eq] at he
  rw [← he,Nat.add_sub_cancel]
  rfl

end

end TruthMines.ParityPolicy
