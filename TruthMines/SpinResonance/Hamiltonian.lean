module

public import TruthMines.SpinResonance.Bits
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

/-- N interior sites, with one boundary site on each end. -/
abbrev Sites (N : ℕ) := Fin (N+2)
abbrev Bonds (N : ℕ) := Fin (N+1)

/-- Down spins in the standard spin basis. -/
abbrev Config (N : ℕ) := Finset (Sites N)
abbrev Spin (N : ℕ) := EuclideanSpace ℂ (Config N)
abbrev Op (N : ℕ) := Spin N →ₗ[ℝ] Spin N

def ket (s : Config N) : Spin N := EuclideanSpace.single s 1

@[simp] theorem ket_apply (s t : Config N) : ket s t = if t = s then 1 else 0 :=
  PiLp.single_apply 2 ℂ s 1 t

@[simp] theorem ket_norm (s : Config N) : ‖ket s‖ = 1 := by
  exact (PiLp.norm_single 2 (fun _ : Config N => ℂ) s 1).trans norm_one

def vacuum (N : ℕ) : Spin N := ket ∅

def diagonal (d : Config N → ℝ) : Op N where
  toFun u := WithLp.toLp 2 fun s => d s • u s
  map_add' u v := by ext s; simp [smul_add]
  map_smul' c u := by ext s; simp [mul_left_comm]

@[simp] theorem diagonal_apply (d : Config N → ℝ) (u : Spin N) (s : Config N) :
    diagonal d u s = d s • u s := rfl

theorem diagonal_symm (d : Config N → ℝ) : SymmetricOp (diagonal d) := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_apply, diagonal_apply, real_inner_smul_left, real_inner_smul_right]

theorem diagonal_ket (d : Config N → ℝ) (s : Config N) : diagonal d (ket s) = d s • ket s := by
  apply PiLp.ext
  intro t
  by_cases h : t = s <;> simp [h]

def exchange (j : Bonds N) : Equiv.Perm (Sites N) := Equiv.swap j.castSucc j.succ

def permute (j : Bonds N) : Equiv.Perm (Config N) := (exchange j).finsetCongr

theorem permute_twice (j : Bonds N) (s : Config N) : permute j (permute j s) = s := by
  ext i
  simp [permute, exchange, Equiv.finsetCongr_apply, Finset.mem_map_equiv]

def swapOp (j : Bonds N) : Op N where
  toFun u := WithLp.toLp 2 fun s => u (permute j s)
  map_add' u v := by ext s; simp
  map_smul' c u := by ext s; simp

@[simp] theorem swap_apply (j : Bonds N) (u : Spin N) (s : Config N) :
    swapOp j u s = u (permute j s) := rfl

theorem swap_symm (j : Bonds N) : SymmetricOp (swapOp j) := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h := Equiv.sum_comp (permute j) (fun i => ⟪u i, v (permute j i)⟫)
  simpa only [swap_apply, permute_twice] using h

theorem swap_ket (j : Bonds N) (s : Config N) : swapOp j (ket s) = ket (permute j s) := by
  apply PiLp.ext
  intro t
  have he : permute j t = s ↔ t = permute j s := by
    constructor <;> intro h
    · rw [← h, permute_twice]
    · rw [h, permute_twice]
  simp [he]

/-- Open isotropic XXZ in hopping units, with the vacuum energy removed
and an additional shift of -2. Each bond is I minus the spin swap.
The field at i multiplies the down-spin occupation at i. -/
def xxz (w : Sites N → ℝ) : Op N :=
  diagonal (fun s => (∑ i ∈ s, w i) - 2) +
    ∑ j : Bonds N, (LinearMap.id - swapOp j : Op N)

theorem xxz_action (w : Sites N → ℝ) (u : Spin N) :
    xxz w u = diagonal (fun s => (∑ i ∈ s, w i) - 2) u + ∑ j : Bonds N, (u - swapOp j u) := by
  simp only [xxz, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]

theorem xxz_symm (w : Sites N → ℝ) : SymmetricOp (xxz w) := by
  intro u v
  rw [xxz_action, xxz_action, inner_add_left, inner_add_right, diagonal_symm, sum_inner, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sub_left, inner_sub_right, swap_symm]

theorem vacuum_energy (w : Sites N → ℝ) : xxz w (vacuum N) = (-2 : ℝ) • vacuum N := by
  have hv (j : Bonds N) : permute j ∅ = ∅ := by simp [permute]
  simp [xxz_action, vacuum, diagonal_ket, swap_ket, hv]

end TruthMines.SpinResonance
