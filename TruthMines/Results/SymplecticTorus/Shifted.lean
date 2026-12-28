module

public import TruthMines.Results.SymplecticTorus.BlockAction
public import TruthMines.Results.SymplecticTorus.Torsion
public import TruthMines.Results.SymplecticTorus.AffineShifts

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Tetrahedron

open SumZero

/-- Permute the four blocks and add the same diagonal torsion point
in every block, scaled by the induced permutation of the edge colors. -/
def twisted : Action Wreath W periods where
  ρ := linear
  faithful := faithful_linear
  iso := isometric
  integral := preserves
  b := fun g => WithLp.toLp 2 (fun _ => translate g.right)
  cocycle g h := (periods_iff _).mpr fun i => cocycle (g.left i) g.right h.right
  I := diagonal action.I
  J := diagonal action.J
  sqI x := PiLp.ext fun i => action.sqI (x i)
  sqJ x := PiLp.ext fun i => action.sqJ (x i)
  anti x := PiLp.ext fun i => action.anti (x i)
  commI g x := PiLp.ext fun i => action.commI (g.left i) (x (g.right.val⁻¹ i))
  commJ g x := PiLp.ext fun i => action.commJ (g.left i) (x (g.right.val⁻¹ i))
  irreducible := irreducible_linear

/-- A three-cycle acts on its remaining block by a pure nonzero translation. -/
lemma no_fixed (x : W) : twisted.act (outside cycle) x - x ∉ periods := by
  intro hx
  have h := (periods_iff _).mp hx 0
  change perm 1 (x 0) + (1 : ℕ) • d - x 0 ∈ lattice at h
  rw [map_one,one_smul] at h
  exact torsion (show d ∈ lattice by simpa using h)

def mirror : Wreath := inside 0 s

lemma mirror_normal :
    twisted.normal mirror = LinearMap.range ((incl 0).comp (action.normal s).subtype) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,action.move_mem s (x 0)⟩,(inner_diff 0 s x).symm⟩
  · rintro _ ⟨⟨_,w,rfl⟩,rfl⟩
    refine ⟨incl 0 w,?_⟩
    rw [Action.move_apply]
    change incl 0 w - linear (inside 0 s) (incl 0 w) = _
    rw [inner_diff,entry,ite_eq_left rfl]
    rfl

lemma reflective : twisted.sector mirror 0 := by
  constructor
  · have inj : Function.Injective ((incl 0).comp (action.normal s).subtype) :=
      (incl_inj 0).comp Subtype.val_injective
    rw [mirror_normal,← (LinearEquiv.ofInjective _ inj).finrank_eq]
    exact zero_sector.1
  · rw [Action.act,map_zero,zero_add,sub_zero]
    apply (periods_iff _).mpr
    intro i
    change (0 : ℕ) • d ∈ lattice
    rw [zero_smul]
    exact lattice.zero_mem

lemma along (k : Wreath) (hc : Commute k mirror) :
    twisted.ρ k (incl 0 tangent) = incl 0 tangent := by
  have eq := congrArg (fun a : Wreath => a.left 0) hc.eq
  change k.left 0 * Pi.mulSingle (M := fun _ : B => P) 0 s (k.right.val⁻¹ 0) =
    Pi.mulSingle (M := fun _ : B => P) 0 s 0 * k.left 0 at eq
  rw [Pi.mulSingle_eq_same] at eq
  have h : k.right.val⁻¹ 0 = 0 := by
    by_contra hn
    rw [Pi.mulSingle_eq_of_ne hn,mul_one] at eq
    have he : s = 1 := mul_right_cancel (eq.symm.trans (one_mul _).symm)
    exact (by decide : s ≠ 1) he
  rw [h,Pi.mulSingle_eq_same] at eq
  have e : k.right.val 0 = 0 := by
    rw [Equiv.Perm.inv_def,k.right.val.symm_apply_eq] at h
    exact h.symm
  change linear k (incl 0 tangent) = _
  rw [lift_incl,e,tangent_fixed _ eq]

lemma third : twisted.hasThird := by
  right
  refine ⟨mirror,0,incl 0 tangent,reflective,?_,along _ (Commute.refl _),fun k h _ => along k h⟩
  exact fun e => nonzero (incl_inj 0 (e.trans (map_zero _).symm))

theorem attained : Attained := by
  let : NormedSpace ℝ W := InnerProductSpace.toNormedSpace
  have hk : twisted.kummer := Action.kummer_of_mirror (g := mirror) third ⟨0,reflective⟩
  exact ⟨W,Wreath,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    periods,inferInstance,inferInstance,twisted,dimension,
    hk,outside cycle,no_fixed⟩

end TruthMines.Results.SymplecticTorus.Tetrahedron
