module
public import TruthMines.Results.MyersPerryRigidity.FlatDivision
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostFlatQuotients5
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If u and its transverse derivative are divisible by the same
positive power, u gains a power. The identity holds on the signed
domain including the face. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {V H : Set Vec5} {s u : Scalar} {L : VecField5} {m : Sym2Field5}

theorem powers_to_flat (h : Patch m V) (hi : H ⊆ V)
    (hs : ContDiffOn ℝ ∞ s V) (hz : ∀ x ∈ H, s x = 0)
    (hu : ContDiffOn ℝ ∞ u V) (hp : ∀ n : ℕ, HasPower V V s n u) :
    AmbientFlat5 V H u := by
  refine ⟨hu,fun x hx J => ?_⟩
  obtain ⟨q,hq,he⟩ := hp (J.length+1)
  have hq' : u =ᶠ[𝓝 x] (fun y => s y^(J.length+1) * q y) := by
    filter_upwards [h.ho.mem_nhds (hi hx)] with y hy
    simpa only [zpow_natCast] using he hy
  rw [iterPderiv5_congr_nhds J hq']
  exact iterPderiv5_radial_pow_zero h.ho hs hq (hi hx) (hz _ hx) J (Nat.lt_succ_self _)

theorem gain_power (h : Patch m V) (hs : ContDiffOn ℝ ∞ s V)
    (hl : ContDiffOn ℝ ∞ L V) (hd : ∀ x ∈ V, along L s x = 1)
    {n : ℕ} (hu : HasPower V V s ((n+1:ℕ):ℤ) u)
    (hdu : HasPower V V s ((n+1:ℕ):ℤ) (along L u)) :
    HasPower V V s ((n+1+1:ℕ):ℤ) u := by
  obtain ⟨q,hq,he⟩ := hu
  obtain ⟨p,hp,he'⟩ := hdu
  have HE : EqOn u (fun y => s y^(n+1) * q y) V :=
    fun _ hy => by simpa only [zpow_natCast] using he hy
  refine ⟨_,(hp.sub (Transport.cd_along h hl hq)).div_const ((n:ℝ)+1),?_⟩
  intro x hx
  have hd' : along L u x =
      ((n:ℝ)+1)*s x^n*q x*along L s x + s x^(n+1)*along L q x := by
    unfold along
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_congr h.ho hx HE i,
      pd_prod (diff h hx (hs.pow (n+1))) (diff h hx hq) i,
      pderiv5_pow_native5 h.ho hs n i hx]
    ring
  rw [hd x hx,he' hx] at hd'
  simp only [zpow_natCast,mul_one] at hd'
  dsimp only
  rw [HE hx,zpow_natCast,← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination -(s x) * hd'

end Multiplier

end TruthMines.Results.MyersPerryRigidity
