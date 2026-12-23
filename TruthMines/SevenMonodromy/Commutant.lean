module

public import TruthMines.SevenMonodromy.Irreducible

/-!
# The exact endomorphism field of the moving system

The stabilizer of the last real multiplication line determines an
endomorphism on that line. Irreducibility makes the extension unique.
The integral operator u satisfies u²−5u+1=0.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

def Central (f : Six →ₗ[ℚ] Six) (a : Sq 6) : Prop :=
  ∀ v, f (action a v) = action a (f v)

def Commutant (f : Six →ₗ[ℚ] Six) : Prop :=
  Central f local0 ∧ Central f local1 ∧ Central f local2 ∧
    Central f local3 ∧ Central f local4

theorem action_mul (a b : Sq 6) (v : Six) : action (a*b) v = action a (action b v) := by
  simp only [action, mulVecLin_apply, scalar, map_mul, mulVec_mulVec]

def fieldMap (x y : ℚ) : Six →ₗ[ℚ] Six :=
  x • LinearMap.id + y • action unit

theorem fieldMap_apply (x y : ℚ) (v : Six) :
    fieldMap x y v = x • v + y • action unit v := rfl

theorem fieldMap_axis (x y : ℚ) : fieldMap x y (axis 1 0) = axis x y := by
  rw [fieldMap_apply]
  funext i
  fin_cases i <;> simp [axis, action, scalar_apply, unit, Entries.read, mulVec,
    dotProduct, Fin.sum_univ_succ]

theorem fieldMap_central (x y : ℚ) {a : Sq 6} (ha : Compatible a) :
    Central (fieldMap x y) a := by
  intro v
  rw [fieldMap_apply, fieldMap_apply, map_add, map_smul, map_smul,
    ← action_mul, ← action_mul, ha.2.1]

theorem fieldMap_commutant (x y : ℚ) : Commutant (fieldMap x y) := by
  obtain ⟨a,b,c,d,e⟩ := compatible
  exact ⟨fieldMap_central _ _ a, fieldMap_central _ _ b, fieldMap_central _ _ c,
    fieldMap_central _ _ d, fieldMap_central _ _ e⟩

theorem Central.sub {f g : Six →ₗ[ℚ] Six} {a : Sq 6} (hf : Central f a) (hg : Central g a) :
    Central (f-g) a := by
  intro v
  simp only [LinearMap.sub_apply, hf v, hg v, map_sub]

theorem Central.preserves_ker {f : Six →ₗ[ℚ] Six} {a : Sq 6} (hf : Central f a) :
    ∀ v ∈ f.ker, action a v ∈ f.ker := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hf, hv, map_zero]

theorem axis_fixed : action local0 (axis 1 0) = axis 1 0 := by
  funext i
  fin_cases i <;> simp [axis, action, scalar_apply, local0, Entries.read, mulVec,
    dotProduct, Fin.sum_univ_succ]

theorem fixed_axis {v : Six} (h : action local0 v = v) : axis (v 4) (v 5) = v := by
  have e := projection v
  unfold P at e
  rw [h] at e
  funext i
  have ee := congrFun e i
  fin_cases i <;> simp [axis] at ee ⊢ <;> linarith

theorem commutant_iff (f : Six →ₗ[ℚ] Six) :
    Commutant f ↔ ∃ x y : ℚ, f = fieldMap x y := by
  constructor
  · rintro ⟨ha,hb,hc,_⟩
    let v := f (axis 1 0)
    have hv : action local0 v = v := by
      unfold v
      rw [← ha, axis_fixed]
    let g := fieldMap (v 4) (v 5)
    obtain ⟨ga,gb,gc,_⟩ := fieldMap_commutant (v 4) (v 5)
    have hs : Stable (f-g).ker :=
      ⟨(ha.sub ga).preserves_ker, (hb.sub gb).preserves_ker, (hc.sub gc).preserves_ker⟩
    have hW : (f-g).ker ≠ ⊥ := by
      intro h
      have hx : axis 1 0 ∈ (f-g).ker := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        exact (fieldMap_axis _ _ |>.trans (fixed_axis hv)).symm
      rw [h, Submodule.mem_bot] at hx
      have := congrFun hx 4
      norm_num [axis] at this
    refine ⟨v 4, v 5, ?_⟩
    have ht := hs.irreducible.resolve_left hW
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht)
  · rintro ⟨x,y,rfl⟩
    exact fieldMap_commutant x y

end

end TruthMines.SevenMonodromy
