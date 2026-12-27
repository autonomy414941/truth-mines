module

public import TruthMines.Results.RingSpinMoments.RealRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two angular identities ensuring flatness at infinity and
elementary flatness at either axis. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable (r : RingData)

lemma nz : 1 - r.nu ≠ 0 := (sub_pos.mpr r.n_lt).ne'

lemma c_ne : c r ≠ 0 := div_ne_zero (by norm_num) (nz r)

lemma k_ne : k r ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ (nz r))

lemma g0_ne : g0 r ≠ 0 := by
  unfold g0
  rw [show 1-r.l+r.nu = 1+r.nu-r.l by ring]
  exact mul_ne_zero (by norm_num) (sub_pos.mpr r.upper).ne'

lemma kc : k r * (1-r.nu) = c r := by
  unfold k c
  have hn := nz r
  field_simp

lemma H0 : H r (-1:ℝ) (-1) = (1-r.nu)*(1-r.l+r.nu)^2 := by
  simp [H]
  ring

lemma HP : 4 * P r (-1:ℝ) (-1) = c r * g0 r^2 := by
  rw [P,H0,← kc]
  simp [g0]
  ring

variable {S : Type*} [CommRing S] [Algebra ℝ S]

lemma g_neg_one : g r (-1:S) = algebraMap ℝ S (g0 r) := by
  simp only [g,g0,map_mul,map_add,map_sub,map_ofNat,map_one]
  ring

lemma F_same (x : S) :
    F r x x = algebraMap ℝ S (c r) * g r x * H r x x := by
  rw [← kc]
  simp only [F,H,G,map_mul,map_sub,map_one]
  ring

lemma F_neg_one (x : S) :
    algebraMap ℝ S (g0 r) * F r x (-1) = 4 * P r (-1) x * H r x (-1) := by
  simp only [g0,F,P,H,G,g,map_mul,map_add,map_sub,map_one,map_ofNat]
  ring

end Chart

end TruthMines.Results.RingSpinMoments
