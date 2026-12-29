module
public import TruthMines.Results.MyersPerryRigidity.HorizonMargin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform lower bound for the actual log-weight gradient form on a signed tube. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
namespace Multiplier.Horizon

variable {m : Sym2Field5} {U K : Set Vec5} {x : Vec5} {s f : Scalar} {c : ℝ}

theorem controlled (hc : 0 < c) (hp : 0 < s x) (hx : s x < c)
    (hb : ∀ u : Triple, ‖u‖ = 1 → c ≤ margin m s f x u) :
    vector m s x 0 ≠ 0 ∧ ∀ u : Triple, constraint s f x u →
      c * ‖rebuild m s x u‖^2 ≤ scaled m s f x u := by
  have hle : |s x| < c := by rwa [abs_of_pos hp]
  have hn (u : Triple) (hu : ‖u‖ = 1) := (le_min_iff.mp
    ((le_max_iff.mp (hb u hu)).resolve_left hle.not_ge))
  constructor
  · have he := (hn (0,1,0) (by simp [Prod.norm_def])).1
    exact abs_pos.mp (hc.trans_le he)
  have hu (u : Triple) (hu : ‖u‖ = 1) (hcon : constraint s f x u) :
      c * ‖rebuild m s x u‖^2 ≤ scaled m s f x u := by
    have he := (hn u hu).2
    simp only [hcon.1,hcon.2,sub_self,abs_zero,le_max_iff,hc.not_ge,false_or] at he
    have hd := (le_div_iff₀ (by positivity : 0 < 1 + ‖rebuild m s x u‖^2)).mp he
    linarith only [hd,hc]
  intro u hs
  by_cases hz : u = 0
  · simp [hz,scaled,rebuild,quadForm5,bilinForm5]
  have hp' := norm_pos_iff.mpr hz
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hp'.ne'
  have he := hu _ hunit (constraint_smul hs _)
  rw [rebuild_smul,scaled_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_pow,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

/-- Test all scalar gradients on the positive side. No stationarity
restriction or transverse frame is needed for this bound. -/
theorem compact_principal (h : Patch m U) (hk : IsCompact K) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn (pair m s s) (fun z => s z * f z) U)
    (hz : ∀ x ∈ K, s x = 0 → onFace m s f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, 0 < s x → s x < c →
      ∀ l : ℝ, 0 ≤ l → ∀ v : Scalar,
        l * (c * ‖vector m v x‖^2) ≤ principal m s (sigma s l) (mu s f l) v x := by
  obtain ⟨c,hc,hd⟩ := compact_margin h hk hi hs hf hz
  refine ⟨c,hc,fun x hx hp hw l hl v => ?_⟩
  obtain ⟨hne,hu⟩ := controlled hc hp hw (hd x hx)
  let A := vector m v x 0 / vector m s x 0
  have hA : vector m v x 0 = A * vector m s x 0 := (div_mul_cancel₀ _ hne).symm
  have hh := hu _ (split_valid h (hi hx) hp (he (hi hx)) v A hA)
  rw [scaled_eq h (hi hx) hs hf he hp,rebuild_split,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt hp.le] at hh
  let V := {y | y ∈ U ∧ 0 < s y}
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (h.ho.mem_nhds hy.1)
      ((hs.continuousOn.continuousAt (h.ho.mem_nhds hy.1)).eventually (Ioi_mem_nhds hy.2))
  have hv : Patch m V := ⟨ho,fun i j => (h.hg i j).mono (fun _ hy => hy.1),
    fun y hy => h.hs y hy.1,fun y hy => h.hd y hy.1⟩
  rw [principal_eq hv ⟨hi hx,hp⟩ (hs.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (div_nonneg hl hp.le))
  exact le_of_eq (by field_simp)

end Multiplier.Horizon

end TruthMines.Results.MyersPerryRigidity
