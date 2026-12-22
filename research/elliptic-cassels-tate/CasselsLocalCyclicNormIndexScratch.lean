import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
import TruthMines.Core.NumberTheory.Arith.Local.Action
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import Mathlib.Analysis.Normed.Field.Ultra

open Filter Topology
open PadicComplex
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local

set_option autoImplicit false
noncomputable section

namespace CasselsLocalCyclicNormIndexScratch

variable (p : ℕ) [Fact p.Prime]

private theorem padicAlgebra_ultrametric (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] :
    IsUltrametricDist L := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap']
  exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] n

@[instance_reducible] private def padicAlgebra_nontrivial (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] :
    NontriviallyNormedField L where
  __ := ‹NormedField L›
  non_trivial := by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    exact ⟨algebraMap ℚ_[p] L x, by rwa [norm_algebraMap']⟩

/-- A small exponential neighborhood on an arbitrary complete p-adic
extension, in the shape needed by the existing norm index theorem.
The actual series is functorial for all isometric ring endomorphisms. -/
theorem exists_equivariant_exponential (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] :
    ∃ E : L → Lˣ, ∃ r > 0,
      (∀ x y, ‖x‖ < r → ‖y‖ < r → E (x+y) = E x * E y) ∧
      Set.InjOn E (Metric.ball 0 r) ∧
      (∀ ε > 0, E '' Metric.ball 0 ε ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ‖(E x : L)‖ = 1) ∧
      (∀ (σ : L →+* L), Isometry σ → ∀ x, ‖x‖ < r → σ (E x).val = (E (σ x)).val) := by
  classical
  let : IsUltrametricDist L := padicAlgebra_ultrametric p L
  let : CharZero L := TruthMines.Core.NumberTheory.Arith.Local.charZero p L
  obtain ⟨Log,hLog⟩ := PadicComplex.exists_log (K := L) p
  let r := expRadius p
  have hr : 0 < r := expRadius_pos p
  have hr1 : r < 1 := expRadius_lt_one p
  have hClose (x : L) (hx : ‖x‖ < r) : ‖NormedSpace.exp x - 1‖ = ‖x‖ :=
    LogTheory.norm_exp_sub_one hx
  let E (x : L) : Lˣ :=
    if hx : ‖x‖ < r then Units.mk0 (NormedSpace.exp x)
      (LogTheory.close_ne ((hClose x hx).trans_lt (hx.trans hr1))) else 1
  have hVal (x : L) (hx : ‖x‖ < r) : (E x).val = NormedSpace.exp x := by
    simp [E,hx]
  refine ⟨E,r,hr,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    have hxy : ‖x+y‖ < r := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
    apply Units.ext
    rw [hVal _ hxy, Units.val_mul, hVal _ hx, hVal _ hy]
    exact LogTheory.exp_add hx hy
  · have hInv : Set.LeftInvOn (fun y : Lˣ => Log y.val) E (Metric.ball 0 r) := by
      intro x hx
      have hxx : ‖x‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      change Log (E x).val = x
      rw [hVal _ hxx]
      exact LogTheory.log_exp hLog hxx
    exact hInv.injOn
  · intro ε hε
    have hu : Tendsto Units.val (𝓝 (1 : Lˣ)) (𝓝 (1 : L)) :=
      Units.continuous_val.tendsto _
    change ∀ᶠ u in 𝓝 (1 : Lˣ), ∃ x ∈ Metric.ball 0 ε, E x = u
    filter_upwards [hu (Metric.ball_mem_nhds (1 : L) (lt_min hr hε))] with u hu'
    change u.val ∈ Metric.ball (1 : L) (min r ε) at hu'
    have hCloseU : ‖u.val - 1‖ < min r ε := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hu'
    have huR : ‖u.val - 1‖ < r := lt_of_lt_of_le hCloseU (min_le_left _ _)
    have hLogNorm : ‖Log u.val‖ = ‖u.val - 1‖ := LogTheory.norm_log hLog huR
    refine ⟨Log u.val,?_,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,hLogNorm]
      exact lt_of_lt_of_le hCloseU (min_le_right _ _)
    · apply Units.ext
      rw [hVal _ (hLogNorm.trans_lt huR)]
      exact LogTheory.exp_log hLog huR
  · intro x hx
    change ‖(E x).val‖ = 1
    rw [hVal _ hx]
    exact LogTheory.close_norm ((hClose x hx).trans_lt (hx.trans hr1))
  · intro σ hσ x hx
    have hσx : ‖σ x‖ < r := (hσ.norm_map_of_map_zero (map_zero σ) x).trans_lt hx
    rw [hVal _ hx,hVal _ hσx]
    have hs := (LogTheory.hasSum_exp hx).map σ.toAddMonoidHom hσ.continuous
    change HasSum (fun n : ℕ => σ (x^n / (n.factorial : L))) (σ (NormedSpace.exp x)) at hs
    have hs' : HasSum (fun n : ℕ => (σ x)^n / (n.factorial : L)) (σ (NormedSpace.exp x)) := by
      simpa only [map_div₀,map_pow,map_natCast] using hs
    exact hs'.unique (LogTheory.hasSum_exp hσx)

/-- Cyclic norm index for actual finite extensions of p-adic fields;
no assumption of a global number-field model of either field. -/
theorem cyclic_norm_index_padic (K L : Type) [NormedField K] [NormedField L]
    [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let : NontriviallyNormedField K := padicAlgebra_nontrivial p K
  let : NontriviallyNormedField L := padicAlgebra_nontrivial p L
  let : IsUltrametricDist K := padicAlgebra_ultrametric p K
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] K L
  let : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  obtain ⟨f,r,hr,hf,hi,ho,hn,he⟩ := exists_equivariant_exponential p L
  refine nonarch_index K L IsUltrametricDist.norm_add_le_max f r hr hf hi ho hn ?_
  intro σ x hx
  exact he σ.toRingHom
    (TruthMines.Core.NumberTheory.Arith.Local.isometry_algHom σ.toAlgHom) x hx

#print axioms exists_equivariant_exponential
#print axioms cyclic_norm_index_padic

end CasselsLocalCyclicNormIndexScratch
