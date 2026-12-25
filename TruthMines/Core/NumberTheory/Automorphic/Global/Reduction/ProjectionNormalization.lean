/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.Covolume

/-! # Uniform normalization of a free idelic module -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Set Filter Topology
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

/-- The compact representatives of the norm-one idele class quotient
normalize every idele modulo one principal idele and a positive real
center. There is no restriction on its module. -/
theorem exists_compact_moduleRepresentatives (K : Type*) [Field K] [NumberField K] :
    ∃ C : Set (Idele K), IsCompact C ∧
      ∀ t : Idele K, ∃ a : Kˣ,∃ c∈C,
        Idele.diag a*t = moduleCenter K (Real.log (Idele.moduleCharacter t))*c := by
  obtain ⟨C,hC,hrep⟩ := exists_compact_cov_ideleNormOne K
  refine ⟨Subtype.val '' C,hC.image continuous_subtype_val,?_⟩
  intro t
  let s := Real.log (Idele.moduleCharacter t)
  let x : IdeleNormOne K := ⟨t*(moduleCenter K s)⁻¹,by
    change Idele.moduleCharacter (t*(moduleCenter K s)⁻¹)=1
    rw [map_mul,map_inv,moduleCenter_module,Real.exp_log (Idele.moduleCharacter_pos t),
      mul_inv_cancel₀ (Idele.moduleCharacter_pos t).ne']⟩
  obtain ⟨c,hc,δ,hδ⟩ := hrep x
  have hd : Idele.diag δ=c.val⁻¹*(t*(moduleCenter K s)⁻¹) := congrArg Subtype.val hδ
  have he : Idele.diag δ⁻¹*t=c.val*moduleCenter K s := by
    rw [map_inv,hd,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,inv_inv]
    calc
      _ = c.val*moduleCenter K s*(t⁻¹*t) := by ac_rfl
      _ = _ := by simp
  exact ⟨δ⁻¹,c.val,⟨c,hc,rfl⟩,by simpa [s,mul_comm] using he⟩

private theorem realCenter_eval_fin (w : FinPlace K) (s : ℝ) :
    realCenterIdele (K:=K) s (.fin w)=1 := by
  unfold realCenterIdele
  change Idele.eval (.fin w) (∏ x : InfinitePlace K, Idele.single (.inf x)
    (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
      (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)))) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun x _=>by simp [Idele.eval,Idele.single]

private theorem realCenter_eval_inf (w : InfinitePlace K) (s : ℝ) :
    realCenterIdele (K:=K) s (.inf w) =
      Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
        (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)) := by
  unfold realCenterIdele
  change Idele.eval (.inf w) (∏ x : InfinitePlace K, Idele.single (.inf x)
    (Units.map (algebraMap ℝ (Place.inf x).Completion).toMonoidHom
      (Units.mk0 (Real.exp s) (Real.exp_ne_zero s)))) = _
  rw [map_prod,Finset.prod_eq_single w]
  · simp [Idele.eval,Idele.single]
  · intro x _ hx; simp [Idele.eval,Idele.single,hx]
  · exact fun h=>(h (Finset.mem_univ w)).elim

/-- Multiplying a sufficiently small real split center by an integer
bounded by M leaves the actual scalar in the universal compact
adelic height-one box. The center has finite components exactly one. -/
theorem small_moduleCenter_multiple_height_le_one
    (m M : ℕ) (hm : m≤M) (s : ℝ)
    (hs : s≤-(Module.finrank ℚ K:ℝ)*M) :
    ((m:Adele K)*Idele.toAdele (moduleCenter K s)).height≤1 := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0<d := Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K))
  have hs' : s/d≤-(M:ℝ) := (div_le_iff₀ hd).2 (by simpa [d,mul_comm,neg_mul] using hs)
  have hn (v : Place K) :
      ‖((m:Adele K)*Idele.toAdele (moduleCenter K s)) v‖≤1 := by
    change ‖(m:v.Completion)*(moduleCenter K s v).val‖≤1
    rw [norm_mul]
    cases v with
    | fin w =>
      rw [moduleCenter,realCenter_eval_fin,Units.val_one,norm_one,mul_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    | inf w =>
      have hm' : ‖(m:(Place.inf w).Completion)‖=(m:ℝ) := by
        rw [← map_natCast (algebraMap ℝ (Place.inf w).Completion),norm_algebraMap']
        simp
      rw [hm',moduleCenter,realCenter_eval_inf]
      change (m:ℝ)*‖algebraMap ℝ (Place.inf w).Completion (Real.exp (s/d))‖≤1
      rw [norm_algebraMap',Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (M:ℝ)*Real.exp (-(M:ℝ)) :=
          mul_le_mul (Nat.cast_le.mpr hm) (Real.exp_le_exp.mpr hs') (Real.exp_pos _).le (Nat.cast_nonneg _)
        _ ≤ 1 := by
          rw [Real.exp_neg]
          change (M:ℝ) / Real.exp M≤1
          rw [div_le_iff₀ (Real.exp_pos _),one_mul]
          linarith [Real.add_one_le_exp (M:ℝ)]
  unfold Adele.height
  rw [show (fun v : Place K=>max 1 (v.moduleCharacter (((m:Adele K)*Idele.toAdele (moduleCenter K s)) v)))=
    fun _=>1 from funext fun v=>max_eq_left (pow_le_one₀ (norm_nonneg _) (hn v))]
  simp

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
