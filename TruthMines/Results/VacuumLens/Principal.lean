module

public import TruthMines.Results.VacuumLens.Expansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided Laurent coefficients as punctured limits
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

/-- Scale for the leading coefficient at a pole.
The two ends use opposite local coordinates. -/
@[expose] noncomputable def weight (h a x : ℝ) : ℝ :=
  if h=0 ∧ a=0 then (x-a)^2 else x-a

theorem punctured_id (a : ℝ) : Tendsto (fun x => x) (𝓝[≠] a) (𝓝 a) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem punctured_gap (a : ℝ) : Tendsto (fun x => x-a) (𝓝[≠] a) (𝓝 0) := by
  simpa using (punctured_id a).sub_const a

theorem weight_zero (h a : ℝ) : Tendsto (weight h a) (𝓝[≠] a) (𝓝 0) := by
  unfold weight
  by_cases he : h=0 ∧ a=0
  · simpa only [he,↓reduceIte,zero_pow (by decide : (2:ℕ)≠0)] using! (punctured_gap a).pow 2
  simpa only [he,↓reduceIte] using! punctured_gap a

theorem reflect (h a : ℝ) : Tendsto (fun x => h-x) (𝓝[≠] a) (𝓝[≠] (h-a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(punctured_id a).const_sub h,?_⟩
  filter_upwards [punctured_ne a a] with x hx
  exact fun he => hx (sub_right_inj.mp he)

/-- Ordinary leading and next coefficients, without a rank condition. -/
@[expose] def Leading (F : ℝ → Mat) (h a : ℝ) (M : Mat) : Prop :=
  ∀ i j, Tendsto (fun x => weight h a x*F x i j) (𝓝[≠] a) (𝓝 (M i j))

@[expose] def Subleading (F : ℝ → Mat) (D R : Mat) : Prop :=
  ∀ i j, Tendsto (fun x => x*F x i j-D i j/x) (𝓝[≠] 0) (𝓝 (R i j))

namespace Expansion
variable {s : Finset ℝ} {h b a : ℝ} {F : ℝ → Mat} (p : Expansion s h b F)

@[expose] noncomputable def top (a : ℝ) : Mat := if h=0 ∧ a=0 then p.D else p.R a

private theorem affine_limit (i j : Fin 3) (b a : ℝ) :
    Tendsto (fun x => affine b x i j) (𝓝[≠] a) (𝓝 (affine b a i j)) := by
  fin_cases i <;> fin_cases j <;>
    first | exact tendsto_const_nhds | exact (punctured_id a).const_sub b

private theorem residue (ha : a ∈ s) (i j : Fin 3) :
    Tendsto (fun x => (x-a)*(F x i j - p.D i j/x^2)) (𝓝[≠] a) (𝓝 (p.R a i j)) := by
  have ht (c : ℝ) (hc : c ∈ s.erase a) :
      Tendsto (fun x => p.R c i j/(x-c)) (𝓝[≠] a) (𝓝 (p.R c i j/(a-c))) :=
    tendsto_const_nhds.div ((punctured_id a).sub_const c)
      (sub_ne_zero.mpr (mem_erase.mp hc).1.symm)
  have hs := (affine_limit i j b a).add (tendsto_finsetSum _ ht)
  have hm := ((punctured_gap a).mul hs).const_add (p.R a i j)
  rw [zero_mul,add_zero] at hm
  refine hm.congr' ?_
  filter_upwards [avoid_near s a,punctured_ne a a] with x hx hn
  have hz := sub_ne_zero.mpr hn
  rw [p.value x hx,← add_sum_erase s (fun c => p.R c i j/(x-c)) ha]
  field_simp
  ring

theorem subleading (hz : 0 ∈ s) : Subleading F p.D (p.R 0) := by
  intro i j
  refine (p.residue hz i j).congr' ?_
  filter_upwards [punctured_ne 0 0] with x hx
  field_simp
  ring

theorem simple (ha : a ∈ s) (he : ¬(h=0 ∧ a=0)) (i j : Fin 3) :
    Tendsto (fun x => (x-a)*F x i j) (𝓝[≠] a) (𝓝 (p.R a i j)) := by
  by_cases hh : h=0
  · have hn : a ≠ 0 := fun hm => he ⟨hh,hm⟩
    have ht := (punctured_gap a).mul ((tendsto_const_nhds (x := p.D i j)).div
      ((punctured_id a).pow 2) (pow_ne_zero _ hn))
    have hm := (p.residue ha i j).add ht
    rw [zero_mul,add_zero] at hm
    exact hm.congr' (Eventually.of_forall fun x => by simp only [Pi.div_apply]; ring)
  simpa [p.extra hh] using p.residue ha i j

theorem leading (ha : a ∈ s) : Leading F h a (p.top a) := by
  intro i j
  by_cases he : h=0 ∧ a=0
  · obtain ⟨rfl,rfl⟩ := he
    have hm := ((punctured_id 0).mul (p.subleading ha i j)).const_add (p.D i j)
    rw [zero_mul,add_zero] at hm
    unfold top weight
    simp only [and_self,↓reduceIte,sub_zero]
    refine hm.congr' ?_
    filter_upwards [punctured_ne 0 0] with x hx
    field_simp
    ring
  simpa only [top,weight,he,↓reduceIte] using! p.simple ha he i j

end Expansion

end TruthMines.Results.VacuumLens
