module

public import TruthMines.Results.SymplecticTorus.Tetrahedron
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Tetrahedron

open SumZero

/-- A lift of a diagonal point of order three on a sum-zero torus. -/
def d : T := (1/3 : ℝ) • tangent

lemma unit_mem : basis 0 ∈ baseLattice := Submodule.subset_span ⟨0,rfl⟩

lemma period : (3 : ℕ) • d ∈ lattice := by
  have hh : (3 : ℕ) • d = tangent := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,d,smul_smul]
    norm_num
  rw [hh,row_lattice]
  refine ⟨unit_mem,?_⟩
  change -(2 : ℝ) • basis 0 ∈ baseLattice
  rw [neg_smul,two_smul]
  exact baseLattice.neg_mem (baseLattice.add_mem unit_mem unit_mem)

lemma torsion : d ∉ lattice := by
  intro h
  have hm : (1/3 : ℝ) • basis 0 ∈ baseLattice := ((row_lattice d).mp h).1
  obtain ⟨k,hk⟩ := (basis.mem_span_iff_repr_mem ℤ _).mp hm 0
  rw [map_smul,Finsupp.smul_apply,basis.repr_self,Finsupp.single_eq_same,
    smul_eq_mul,mul_one] at hk
  change (k : ℝ) = 1/3 at hk
  have hl : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have hr : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega

lemma perm_d (p : P) : perm p d - d ∈ lattice := by
  have diff (i j : Fin 3) : d.val i - d.val j ∈ baseLattice := by
    change (1/3 : ℝ) • tangent.val i - (1/3 : ℝ) • tangent.val j ∈ baseLattice
    rw [tangent_rows,tangent_rows]
    split <;> split
    · rw [sub_self]; exact baseLattice.zero_mem
    · convert baseLattice.neg_mem unit_mem using 1
      module
    · convert unit_mem using 1
      module
    · rw [sub_self]; exact baseLattice.zero_mem
  exact (row_lattice _).mpr ⟨diff (p⁻¹ 1) 1,diff (p⁻¹ 2) 2⟩

def translate (a : H) := (χ a.val).val • d

lemma cocycle (p : P) (a b : H) :
    perm p (translate b) + translate a - translate (a * b) ∈ lattice := by
  let r := (χ a.val).val
  let u := (χ b.val).val
  have h : (r + u) • d - ((r + u) % 3) • d ∈ lattice := by
    have h' : ((r + u) / 3) • (3 • d) ∈ lattice :=
      lattice.smul_of_tower_mem _ period
    have e : (r + u) • d = ((r + u) % 3) • d + ((r + u) / 3) • (3 • d) := by
      rw [← mul_smul,← add_smul,Nat.mod_add_div']
    rw [e,add_sub_cancel_left]
    exact h'
  have hp := lattice.smul_of_tower_mem u (perm_d p)
  rw [smul_sub] at hp
  unfold translate
  rw [add,ZMod.val_add,map_nsmul]
  change u • perm p d + r • d - ((r + u) % 3) • d ∈ lattice
  rw [add_smul] at h
  convert lattice.add_mem hp h using 1
  abel

end TruthMines.Results.SymplecticTorus.Tetrahedron
