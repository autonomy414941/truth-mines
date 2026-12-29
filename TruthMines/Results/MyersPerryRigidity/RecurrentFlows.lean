module
public import TruthMines.Results.MyersPerryRigidity.Recurrence
public import TruthMines.Results.MyersPerryRigidity.DetectMotion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract time on the cover and use differences of integer samples as near-periodic flows. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {V : VecField5} {i : I}

def timeField : VecField5 := fun _ => basisVec5 0

theorem recurrent_flows (ht : generates D timeField translate)
    (ho : generates D V D.orbit) (p : D.region) (hi : i ≠ 0) :
    ∃ (Y : ℕ → VecField5) (Ψ : ℕ → ℝ → VecField5), (∀ n, generates D (Y n) (Ψ n)) ∧
      (∀ n, |V p i| ≤ |Y n p i|) ∧
      Tendsto (fun n => jet (Ψ n 1) p) atTop (𝓝 (base p)) := by
  let a (n : ℕ) := -(D.orbit n p 0)
  let Z (n : ℕ) := (a n) • timeField + (n:ℝ) • V
  let Φ (n : ℕ) (s : ℝ) := translate (s * a n) ∘ D.orbit (s * n)
  have h (n) : generates D (Z n) (Φ n) := (ht.scale _).add (ho.scale _)
  obtain ⟨K,hk,hU,hK⟩ := D.compact_level (D.valid p.property)
  have h₁ (n) : Φ n 1 p ∈ insert p.val K := by
    apply mem_insert_of_mem
    simp only [Φ,Function.comp_apply,one_mul]
    exact hK _ ((ho.2 _).maps p.property) ((ho.2 _).param _ p.property)
  have h₂ (n) : EqOn (Φ n (-1) ∘ Φ n 1) id D.region := by
    intro x hx
    rw [Function.comp_apply,← (h n).1.add _ _ hx,neg_add_cancel,(h n).1.initial _ hx]
    rfl
  obtain ⟨φ,hφ,hl⟩ := recurrence (hk.insert _) (insert_subset p.property hU)
    (mem_insert p.val K) (fun n => ((h n).2 1).toMotion)
    (fun n => ((h n).2 (-1)).toMotion) h₁ h₂
  refine ⟨fun n => (-1:ℝ) • Z (φ n) + Z (φ (n+1)),
    fun n s => Φ (φ n) (s*(-1)) ∘ Φ (φ (n+1)) s,
    fun n => ((h _).scale _).add (h _),?_,by simpa only [one_mul] using hl⟩
  intro n
  have hφ' : 1 ≤ (φ (n+1) : ℝ) - (φ n : ℝ) := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hφ (Nat.lt_succ_self n)
  have hz : timeField p i = 0 := by simp [timeField,basisVec5,hi]
  simp only [Z,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
    hz,smul_eq_mul,mul_zero,zero_add,neg_one_mul,neg_add_eq_sub,← sub_mul,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (hφ'.trans (le_abs_self _))

theorem periodic_flow (ht : generates D timeField translate)
    (ho : generates D V D.orbit) (p : D.region) (hi : i ≠ 0) (hp : V p i ≠ 0) :
    ∃ X Φ, generates D X Φ ∧ EqOn (Φ 1) id D.region ∧ X p i ≠ 0 := by
  obtain ⟨Y,Ψ,hY,hb,hl⟩ := recurrent_flows ht ho p hi
  obtain ⟨σ,hs⟩ := section_exists D p
  obtain ⟨g,hg,hc⟩ := cancel (fun s => (ht.2 s).toMotion) (fun s => (ho.2 s).toMotion) σ hs
  let j (n : ℕ) := jet (Ψ n 1) p
  have hu : Continuous (fun w : W D p => w.val.1 i) :=
    (proj5CLM i).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have ha : Tendsto (fun n => (σ (g (j n))).val p i) atTop (𝓝 0) := by
    have hv : (fun n => (σ (g (j n))).val p i) = (fun w : W D p => w.val.1 i) ∘ g ∘ j :=
      funext fun n => congrArg (fun z : Frame => z.1 i) (hs _)
    rw [hv]
    exact (hu.tendsto 0).comp (hg.comp hl)
  obtain ⟨n,he,hs'⟩ := ((hl.eventually hc).and (ha.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < |V p i| by simpa using abs_pos.mpr hp)))).exists
  have h₁ := family_generates (Q := W D p) σ (g (j n))
  refine ⟨_,_,h₁.add (hY n),he _ ((hY n).2 1) rfl,?_⟩
  intro hz
  have hh : |(σ (g (j n))).val p i| < |V p i| := hs'
  change (σ (g (j n))).val p i + Y n p i = 0 at hz
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg] at hh
  exact hh.not_ge (hb n)

end Returns

end TruthMines.Results.MyersPerryRigidity
