module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section CentralHighAnti
local notation "PV" => AbelianCover 3
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local instance (p q : ℕ) : Module.Finite ℂ (TorusDolbeaultCohomology L₃ p q) :=
  Module.Finite.of_injective (torusTotalDolbeaultLof L₃ p q) (by
    intro a b h
    exact DirectSum.of_injective (p,q)
      (by simpa only [torusTotalDolbeaultLof,DirectSum.lof_eq_of] using h))

/-- A true scalar pure cochain on the central torus vanishes if its
anti-holomorphic degree exceeds three. The proof uses the actual Hodge
weight and linear holomorphic contractions, not a dimension proxy. -/
private theorem ttCentralHighAnti_weight (p k : ℕ) (hp : p≤k) (hq : 3<k-p)
    (a : Alt k PV) (ha : K a=weight k p • a) : a=0 := by
  induction p generalizing k with
  | zero =>
    have hz' (b : Alt (0+k) PV) (hb : K b = weight (0+k) 0 • b) : b = 0 := by
      let z : torusPureCovectors (E:=PV) 0 k := ⟨b,(mem_torusPureCovectors_iff 0 k b).2 hb⟩
      let : Module.Finite ℂ (torusPureCovectors (E:=PV) 0 k) :=
        Module.Finite.equiv (torusDolbeaultEquiv L₃ 0 k).symm
      have hz : Module.finrank ℂ (torusPureCovectors (E:=PV) 0 k)=0 := by
        rw [(torusDolbeaultEquiv L₃ 0 k).finrank_eq,d4CentralAnti_finrank,
          Nat.choose_eq_zero_of_lt (by omega : 3<k)]
      let : Subsingleton (torusPureCovectors (E:=PV) 0 k) := Module.finrank_zero_iff.mp hz
      exact congrArg Subtype.val (Subsingleton.elim z 0)
    exact (Eq.mp (congrArg (fun n => ∀ b : Alt n PV,
      K b = weight n 0 • b → b = 0) (Nat.zero_add k)) hz') a ha
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hι (z : PV) : holomorphicInterior z a=0 :=
        ih k (by omega) (by omega) _ (holomorphicInterior_weight a p ha z)
      have hcons (z : PV) (v : Fin k→PV) :
          a (Matrix.vecCons (Complex.I • z) v)=-Complex.I*a (Matrix.vecCons z v) := by
        have hh := congrArg (fun b : Alt k PV=>b v) (hι z)
        simp only [holomorphicInterior_eq,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply,smul_eq_mul] at hh
        have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
        change a (Matrix.vecCons z v)=Complex.I*a (Matrix.vecCons (Complex.I • z) v) at he
        calc
          _=-Complex.I*(Complex.I*a (Matrix.vecCons (Complex.I • z) v)) := by rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
          _=_ := by rw [←he]
      have hslot (v : Fin (k+1)→PV) (i : Fin (k+1)) :
          a (Function.update v i (Complex.I • v i))=-Complex.I*a v := by
        rw [← Fin.insertNth_removeNth i (Complex.I • v i) v,a.map_insertNth,hcons,←smul_eq_mul,
          smul_comm ((-1:ℤ)^(i:ℕ)) (-Complex.I),←a.map_insertNth,Fin.insertNth_self_removeNth]
        rfl
      ext v
      have hv := congrArg (fun b : Alt (k+1) PV=>b v) ha
      change K a v = (weight (k+1) (p+1) • a) v at hv
      rw [K_apply] at hv
      simp only [TorusHodge.Slots.J_apply] at hv
      have hsum : (∑ i : Fin (k+1), a (Function.update v i (Complex.I • v i))) =
          ((k+1 : ℕ):ℂ) * (-Complex.I * a v) := by
        calc
          _ = ∑ _ : Fin (k+1), -Complex.I * a v :=
            Finset.sum_congr rfl (fun i _ => hslot v i)
          _ = _ := by simp [nsmul_eq_mul]
      rw [hsum] at hv
      simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,weight,
        Nat.cast_add,Nat.cast_one] at hv
      have hf : (2*((p:ℂ)+1)*Complex.I)*a v=0 := by linear_combination -hv
      have hn : (2*((p:ℂ)+1)*Complex.I)≠0 := by
        apply mul_ne_zero _ Complex.I_ne_zero
        exact mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero p)
      exact (mul_eq_zero.mp hf).resolve_left hn

theorem ttCentralHighAnti_form {k p : ℕ} (F : TorusSmoothForm L₃ k)
    (hp : p≤k) (hq:3<k-p) (hF : F∈torusPureForms L₃ p) : F=0 := by
  apply TorusSmoothForm.ext_of_lift
  rw [TorusSmoothForm.lift_zero]
  funext y
  exact ttCentralHighAnti_weight p k hp hq _ ((mem_torusPureForms_iff _ _ _).mp hF y)

end CentralHighAnti
end
end TruthMines.Results.WeakSemiregularityObstruction
