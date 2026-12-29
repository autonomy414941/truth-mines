module

public import TruthMines.Results.VacuumLens.Laurent
public import TruthMines.Results.WeylBlackLens.Continuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The constant term at infinity follows from rationality
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

variable {f : ℝ → ℝ} {h a : ℝ} {S : Finset ℝ}

theorem divide_growth (ht : Tendsto (fun x => x*f x) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  apply (ht.div_atTop tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact mul_div_cancel_left₀ _ hx.ne'

theorem partial_limit (hf : Clears S h f) (hs : 0 ∈ S) (ht : Tendsto f atTop (𝓝 0)) :
    ∃ b, Tendsto (fun x => x*f x) atTop (𝓝 b) := by
  obtain ⟨r,c,_,hr⟩ := hf.fractions hs ht
  have hl := spectralSum (s := S) (fun x => x) (c := r) (b := fun i _ => r i)
    (fun i _ => tendsto_const_nhds)
  have hg := hl.add (spectralConst c)
  rw [add_zero] at hg
  refine ⟨_,hg.congr' ?_⟩
  filter_upwards [Clears.avoid S _ eventually_ne_atTop,eventually_gt_atTop (0:ℝ)] with x hx hh
  rw [hr _ hx,mul_add]
  have := hh.ne'
  field_simp

theorem divide_linear (hf : Clears S h f) (ha : a ∉ S) :
    Clears (insert a S) h (fun x => f x/(x-a)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p,fun x hx => ?_⟩
  have he := not_or.mp (mt Finset.mem_insert.mpr hx)
  have hn := sub_ne_zero.mpr he.1
  rw [Finset.prod_insert ha,← hp _ he.2]
  field_simp

/-- Dividing by one extra linear factor gives a decaying rational
function. Its first moment is the required finite limit. -/
theorem sublinear (hf : Clears S h f) (hs : 0 ∈ S)
    (ht : Tendsto (fun x => f x / x) atTop (𝓝 0)) :
    ∃ b, Tendsto f atTop (𝓝 b) := by
  obtain ⟨u,hu⟩ := (Clears.avoid S atTop eventually_ne_atTop).exists
  let g (x : ℝ) := f x/(x-u)
  have hz : Tendsto g atTop (𝓝 0) := by
    have hh := ht.mul (spectralRatio u)
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop u] with x hx hx'
    have := sub_ne_zero.mpr hx'.ne'
    dsimp only [g]
    field_simp
  obtain ⟨b,hb⟩ := partial_limit (divide_linear hf hu) (Finset.mem_insert_of_mem hs) hz
  have ht' := hb.sub (hz.const_mul u)
  rw [mul_zero,sub_zero] at ht'
  refine ⟨b,ht'.congr' ?_⟩
  filter_upwards [eventually_gt_atTop u] with x hx
  dsimp only [g]
  rw [← sub_mul,mul_div_cancel₀ _ (sub_pos.mpr hx).ne']

end

/-! ## A negative mass coefficient cannot be supplied by nonnegative simple residues -/

section

variable {S : Finset ℝ} {i h : ℝ} {f r : ℝ → ℝ}

theorem right_point (i : ℝ) : Tendsto (fun x => x) (𝓝[>] i) (𝓝 i) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem approach_zero (i : ℝ) : Tendsto (fun x => x-i) (𝓝[>] i) (𝓝 0) := by
  simpa using (right_point i).sub_const i

theorem fraction_residue (r : ℝ → ℝ) (hi : i ∈ S) :
    Tendsto (fun x => (x-i)*(∑ j ∈ S, r j / (x-j))) (𝓝[>] i) (𝓝 (r i)) := by
  have ht (j : ℝ) (hj : j ∈ S.erase i) :
      Tendsto (fun x => r j/(x-j)) (𝓝[>] i) (𝓝 (r j/(i-j))) :=
    tendsto_const_nhds.div ((right_point i).sub_const j)
      (sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm)
  have hm := ((approach_zero i).mul (tendsto_finsetSum _ ht)).const_add (r i)
  rw [zero_mul,add_zero] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← Finset.add_sum_erase S (fun j => r j/(x-j)) hi,mul_add,
    mul_div_cancel₀ _ (sub_pos.mpr (mem_Ioi.mp hx)).ne']

/-- Only the pole at zero can have order two. If the simple scaling
has a finite limit there, its double coefficient is zero. -/
theorem double_vanish {a b : ℝ} (hz : 0 ∈ S)
    (ht : Tendsto (fun x => x*f x) (𝓝[>] 0) (𝓝 b))
    (hf : ∀ x ∉ S, f x = (∑ j ∈ S, r j/(x-j)) + a/x^2) : a = 0 := by
  have hr := fraction_residue r hz
  simp only [sub_zero] at hr
  have he := (right_point 0).mul (ht.sub hr)
  rw [zero_mul] at he
  apply tendsto_nhds_unique tendsto_const_nhds (he.congr' _)
  filter_upwards [self_mem_nhdsWithin,(avoid_near S 0).filter_mono
    (nhdsGT_le_nhdsNE _)] with x hx hx'
  have : 0 < x := hx
  rw [hf x hx',mul_add,add_sub_cancel_left]
  field_simp

theorem residue_budget (hc : Clears S h f) (hz : 0 ∈ S)
    {μ : ℝ} (hμ : 0 < μ) (hm : Tendsto (fun x => x*f x) atTop (𝓝 (-μ)))
    (hs : ∀ i ∈ S, ∃ b ≥ 0, Tendsto (fun x => (x-i)*f x) (𝓝[>] i) (𝓝 b)) :
    False := by
  obtain ⟨r,a,_,hf⟩ := hc.fractions hz (divide_growth hm)
  obtain ⟨b,_,hb⟩ := hs 0 hz
  simp only [sub_zero] at hb
  have ha := double_vanish hz hb hf
  simp only [ha,zero_div,add_zero] at hf
  have hpos : 0 ≤ ∑ j ∈ S, r j := by
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨v,hv,ht⟩ := hs j hj
    have he := fraction_residue r hj
    have hh : r j = v := by
      apply tendsto_nhds_unique he (ht.congr' _)
      filter_upwards [(avoid_near S j).filter_mono (nhdsGT_le_nhdsNE _)] with x hx
      rw [hf x hx]
    exact hh.symm ▸ hv
  have he := spectralSum (s := S) (fun x => x) (c := r) (b := fun i _ => r i)
    (fun i _ => tendsto_const_nhds)
  have hh : (∑ j ∈ S, r j) = -μ := by
    apply tendsto_nhds_unique he (hm.congr' _)
    filter_upwards [Clears.avoid S _ eventually_ne_atTop] with x hx
    rw [hf x hx]
  linarith

end

/-! ## Optimal pole bounds at a simple site and at a puncture -/

open Polynomial

variable {S : Finset ℝ} {i h : ℝ} {f g : ℝ → ℝ}

theorem bound_pole (hc : Clears S h f) (hi : i ∈ S) :
    ∃ b, Tendsto (fun x => (if h = 0 then x else 1)*(x-i)*f x) (𝓝[>] i) (𝓝 b) := by
  obtain ⟨p,hp⟩ := hc
  let D := Clears.divisor (S.erase i)
  have hd : D.eval i ≠ 0 := by
    unfold D
    rw [Clears.eval_divisor]
    exact Clears.outside (Finset.notMem_erase _ _)
  have hn (q : Polynomial ℝ) : Tendsto (fun x => q.eval x) (𝓝[>] i) (𝓝 (q.eval i)) :=
    (q.continuous.tendsto i).mono_left nhdsWithin_le_nhds
  refine ⟨_,((hn p).div (hn D) hd).congr' ?_⟩
  filter_upwards [(avoid_near S i).filter_mono (nhdsGT_le_nhdsNE _)] with x hx
  have hne : x ∉ S.erase i := fun he => hx (Finset.mem_of_mem_erase he)
  simp only [Pi.div_apply,D,← hp x hx,Clears.eval_divisor]
  rw [← Finset.mul_prod_erase S (fun z => x-z) hi]
  field_simp [Clears.outside hne]

theorem simple_limit (hc : Clears S h f) (hi : i ∈ S) (hs : h ≠ 0 ∨ i ≠ 0) :
    ∃ b, Tendsto (fun x => (x-i)*f x) (𝓝[>] i) (𝓝 b) := by
  obtain ⟨b,hb⟩ := bound_pole hc hi
  by_cases hh : h = 0
  · have hn := hs.resolve_left (not_not.mpr hh)
    simp only [hh,ite_true] at hb
    refine ⟨_,(hb.div (right_point i) hn).congr' ?_⟩
    filter_upwards [(punctured_ne i 0).filter_mono (nhdsGT_le_nhdsNE _)] with x hx
    simp only [Pi.div_apply]
    field_simp
  · exact ⟨_,by simpa only [ite_eq_right hh,one_mul] using! hb⟩

theorem lose_order (hm : MeromorphicAt f i)
    (ht : Tendsto (fun x => (x-i)*f x) (𝓝[>] i) (𝓝 0)) :
    ∃ b, Tendsto f (𝓝[>] i) (𝓝 b) := by
  let g := fun x => (x-i)*f x
  have hg : MeromorphicAt g i := ((mero_id i).fun_sub (mero_const i)).fun_mul hm
  have he : g i = 0 := by simp [g]
  have hv : Tendsto g (𝓝[>] i) (𝓝 (g i)) := he.symm ▸ ht
  obtain ⟨b,hb⟩ := right_jet hg (EventuallyEq.refl _ g) hv
  refine ⟨b,hb.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [he,sub_zero]
  exact inv_mul_cancel_left₀ (sub_pos.mpr (mem_Ioi.mp hx)).ne' _

theorem one_lower (hc : Clears S h f) (he : f =ᶠ[𝓝[>] i] g)
    (ht : Tendsto (fun x => (x-i)*g x) (𝓝[>] i) (𝓝 0)) :
    ∃ b, Tendsto g (𝓝[>] i) (𝓝 b) := by
  obtain ⟨b,hb⟩ := lose_order (mero_cleared hc i)
    (ht.congr' (by filter_upwards [he] with x hx using congrArg (_ * ·) hx.symm))
  exact ⟨b,hb.congr' he⟩

end

end TruthMines.Results.WeylBlackLens
