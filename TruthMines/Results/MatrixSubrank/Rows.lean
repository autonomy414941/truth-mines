module

public import TruthMines.Results.MatrixSubrank.Motion
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Spaces of combinations annihilated by specified rows. -/

@[expose] public section

open Finset Module

namespace TruthMines.Results.MatrixSubrank
noncomputable section

variable {K F J L R : Type} [Field K] [Field F] [Fintype R]

def row (A : R → Matrix J L F) (u : J) : (R → F) →ₗ[F] (L → F) where
  toFun x a := ∑ i, x i * A i u a
  map_add' x y := by ext a; simp [add_mul,sum_add_distrib]
  map_smul' c x := by ext a; simp [mul_sum,mul_assoc]

theorem row_apply (A : R → Matrix J L F) (u : J) (x : R → F) (a : L) :
    row A u x a = ∑ i, x i * A i u a := rfl

def rows (A : R → Matrix J L F) (s : Finset J) : (R → F) →ₗ[F] (s → L → F) :=
  LinearMap.pi fun u => row A u.val

theorem mem_kernel (A : R → Matrix J L F) (s : Finset J) (x : R → F) :
    x ∈ (rows A s).ker ↔ ∀ u ∈ s, row A u x = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h u hu => congrFun h ⟨u,hu⟩,fun h => funext fun u => h _ u.property⟩

def nullity (A : R → Matrix J L F) (s : Finset J) : ℕ := finrank F (rows A s).ker

theorem nullity_bound [Fintype L] (A : R → Matrix J L F) (s : Finset J) :
    Fintype.card R ≤ s.card * Fintype.card L + nullity A s := by
  have he := (rows A s).finrank_range_add_finrank_ker
  have hb := (rows A s).range.finrank_le
  rw [finrank_pi] at he
  rw [finrank_pi_fintype] at hb
  simp only [finrank_pi,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at hb
  exact he.symm.le.trans (Nat.add_le_add_right hb _)

def nextRow (A : R → Matrix J L F) (s : Finset J) (v : J) :=
  (row A v).domRestrict (rows A s).ker

theorem next_rank [DecidableEq J] (A : R → Matrix J L F) (s : Finset J) (v : J) :
    finrank F (nextRow A s v).range + nullity A (insert v s) = nullity A s := by
  let P := (rows A s).ker
  have he : (nextRow A s v).ker.map P.subtype = (rows A (insert v s)).ker := by
    rw [nextRow,LinearMap.ker_domRestrict,Submodule.map_comap_subtype]
    ext x
    rw [Submodule.mem_inf,show P = (rows A s).ker from rfl,mem_kernel,mem_kernel,
      LinearMap.mem_ker,Finset.forall_mem_insert,and_comm]
  unfold nullity
  rw [← he,Submodule.finrank_map_subtype_eq]
  exact (nextRow A s v).finrank_range_add_finrank_ker

/-- All indices used by at least one solution. -/
def used (A : R → Matrix J L F) (s : Finset J) : Finset R := by
  classical
  exact univ.filter fun i => ∃ x ∈ (rows A s).ker, x i ≠ 0

theorem mem_used (A : R → Matrix J L F) (s : Finset J) (i : R) :
    i ∈ used A s ↔ ∃ x ∈ (rows A s).ker, x i ≠ 0 := by
  classical
  simp [used]

def onSet (F : Type) [Field F] (t : Finset R) : Submodule F (R → F) where
  carrier := {x | ∀ i ∉ t, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi,hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem dim_onSet (F : Type) [Field F] (t : Finset R) :
    finrank F (onSet F t) ≤ t.card := by
  let e : onSet F t →ₗ[F] (t → F) := LinearMap.pi fun i =>
    (LinearMap.proj i.val).domRestrict (onSet F t)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ t
    · exact congrFun h ⟨i,hi⟩
    · exact (x.property i hi).trans (y.property i hi).symm
  simpa only [finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective he

theorem kernel_supported (A : R → Matrix J L F) (s : Finset J) :
    (rows A s).ker ≤ onSet F (used A s) := by
  intro x hx i hi
  by_contra hn
  exact hi ((mem_used A s i).mpr ⟨x,hx,hn⟩)

end
end TruthMines.Results.MatrixSubrank
