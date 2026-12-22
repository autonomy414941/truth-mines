module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickOrbit

/-! # Gluing analytic orbits across different physical cyclic subspaces

Linear compatibility is *derived* by comparing positive integer samples. The
field insertions in an ordered quantum correlation need not preserve a single
cyclic subspace. Each closed time consequently acts on the full Hilbert space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime CyclicSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

private theorem inClosed {z : ℂ} (hz : z ∈ openHalf) : z ∈ closedHalf :=
  show 0 ≤ z.re from (show 0 < z.re from hz).le

theorem orbit_add (x y : H) {z : ℂ} (hz : z ∈ closedHalf) :
    orbit T hT hn (x+y) z = orbit T hT hn x z + orbit T hT hn y z := by
  let p := fun u : H => (orbit_spec T hT hn u).1
  apply vectors_eq_on_closed (C:=‖x+y‖) (D:=‖x‖+‖y‖) (p (x+y)).hol ((p x).hol.add (p y).hol)
    (p (x+y)).continuous ((p x).continuous.add (p y).continuous)
    (fun w hw => (p _).bound w (inClosed hw))
    (fun w hw => (norm_add_le _ _).trans
      (add_le_add ((p x).bound w (inClosed hw)) ((p y).bound w (inClosed hw)))) _ hz
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Pi.add_apply,(p (x+y)).sample j,(p x).sample j,(p y).sample j,map_add]

theorem orbit_smul (c : ℂ) (x : H) {z : ℂ} (hz : z ∈ closedHalf) :
    orbit T hT hn (c • x) z = c • orbit T hT hn x z := by
  let p := fun u : H => (orbit_spec T hT hn u).1
  have hb (w : ℂ) (hw : w ∈ openHalf) : ‖c • orbit T hT hn x w‖ ≤ ‖c‖*‖x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((p x).bound w (inClosed hw)) (norm_nonneg c)
  have hs (m : ℕ) (hm : 0 < m) :
      orbit T hT hn (c • x) m = c • orbit T hT hn x m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [(p (c • x)).sample j,(p x).sample j,map_smul]
  exact vectors_eq_on_closed (f:=orbit T hT hn (c • x)) (g:=fun w => c • orbit T hT hn x w)
    (p (c • x)).hol ((p x).hol.const_smul c) (p (c • x)).continuous ((p x).continuous.const_smul c)
    (fun w hw => (p _).bound w (inClosed hw)) hb hs hz

def linearAt (z : ℂ) (hz : z ∈ closedHalf) : H →ₗ[ℂ] H where
  toFun x := orbit T hT hn x z
  map_add' x y := orbit_add T hT hn x y hz
  map_smul' c x := orbit_smul T hT hn c x hz

/-- One global operator for every complex time. Off the closed half-plane its
arbitrary choice of zero is not part of any uniqueness assertion. -/
def evolution (z : ℂ) : H →L[ℂ] H := by
  classical
  exact if hz : z ∈ closedHalf then (linearAt T hT hn z hz).mkContinuous 1
    (fun x => by
      change ‖orbit T hT hn x z‖ ≤ 1*‖x‖
      simpa only [one_mul] using (orbit_spec T hT hn x).1.bound z hz) else 0

@[simp] theorem evolution_apply {z : ℂ} (hz : z ∈ closedHalf) (x : H) :
    evolution T hT hn z x = orbit T hT hn x z := by
  unfold evolution
  rw [dite_eq_left hz]
  rfl

theorem evolution_contracts {z : ℂ} (hz : z ∈ closedHalf) : ‖evolution T hT hn z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [evolution_apply T hT hn hz,one_mul]
  exact (orbit_spec T hT hn x).1.bound z hz

theorem evolution_sample (m : ℕ) : evolution T hT hn ((m+1:ℕ):ℂ) = T^(m+1) := by
  ext x
  rw [evolution_apply T hT hn (show ((m+1:ℕ):ℂ) ∈ closedHalf by change 0 ≤ ((m+1:ℕ):ℂ).re; simp; positivity)]
  exact (orbit_spec T hT hn x).1.sample m

theorem evolution_kernel (x : H) : evolution T hT hn 0 x = 0 ↔ T x = 0 := by
  rw [evolution_apply T hT hn zero_mem_half]; exact (orbit_spec T hT hn x).2

theorem evolution_strong (x : H) : ContinuousOn (fun z => evolution T hT hn z x) closedHalf :=
  (orbit_spec T hT hn x).1.continuous.congr (fun _ hz => evolution_apply T hT hn hz x)

theorem evolution_orbit_hol (x : H) : DifferentiableOn ℂ (fun z => evolution T hT hn z x) openHalf :=
  (orbit_spec T hT hn x).1.hol.congr (fun _ hz => evolution_apply T hT hn (inClosed hz) x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
