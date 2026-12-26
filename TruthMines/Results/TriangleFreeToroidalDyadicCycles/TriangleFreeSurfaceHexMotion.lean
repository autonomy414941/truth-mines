module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexAlgebra
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexLattice

/-!
# Normal forms for motions of the hexagonal lattice

The rotation identities are proved for an abstract group. The arithmetic
lemmas identify the possible centers for motions with nonzero rotation
without invoking a development theorem about Euclidean cellulations.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

structure HexMotionGenerators (Γ : Type*) [Group Γ] where
  r : Γ
  s : Γ
  hr : r ^ (6 : ℕ) = 1
  hs : s ^ (2 : ℕ) = 1
  hn : (s * r) ^ (3 : ℕ) = 1

namespace HexMotionGenerators

variable {Γ : Type*} [Group Γ] (M : HexMotionGenerators Γ)

abbrev t : Γ := hexVertical M.r M.s
abbrev u : Γ := hexHorizontal M.r M.s
abbrev n : Γ := M.s * M.r

def shift (p : ℤ × ℤ) : Γ := M.u ^ p.1 * M.t ^ p.2

theorem commute_axes : Commute M.t M.u := hex_axes_commute M.r M.s M.hr M.hs M.hn

@[simp] theorem shift_zero : M.shift 0 = 1 := by simp [shift]

theorem shift_add (p q : ℤ × ℤ) : M.shift (p + q) = M.shift p * M.shift q := by
  simp only [shift, Prod.fst_add, Prod.snd_add, zpow_add]
  calc
    (M.u ^ p.1 * M.u ^ q.1) * (M.t ^ p.2 * M.t ^ q.2) =
        M.u ^ p.1 * (M.u ^ q.1 * M.t ^ p.2) * M.t ^ q.2 := by group
    _ = (M.u ^ p.1 * M.t ^ p.2) * (M.u ^ q.1 * M.t ^ q.2) := by
      rw [(M.commute_axes.symm.zpow_zpow q.1 p.2).eq]
      group

@[simp] theorem shift_neg (p : ℤ × ℤ) : M.shift (-p) = (M.shift p)⁻¹ := by
  have h : M.shift p * M.shift (-p) = 1 := by rw [← M.shift_add, add_neg_cancel, M.shift_zero]
  calc
    M.shift (-p) = (M.shift p)⁻¹ * (M.shift p * M.shift (-p)) := by group
    _ = (M.shift p)⁻¹ := by rw [h, mul_one]

theorem rotate_shift (p : ℤ × ℤ) :
    M.r * M.shift p * M.r⁻¹ = M.shift (hexRotateVec p) := by
  have hv : (MulAut.conj M.r) M.t = M.u := rfl
  have hh : (MulAut.conj M.r) M.u = M.u * M.t⁻¹ := by
    have h := (hex_axes_relation M.r M.s M.hr M.hs M.hn).1
    change hexDiagonal M.r M.s = M.u * M.t⁻¹
    calc
      hexDiagonal M.r M.s = (hexDiagonal M.r M.s * M.t) * M.t⁻¹ := by group
      _ = M.u * M.t⁻¹ := by rw [h]
  change (MulAut.conj M.r) (M.u ^ p.1 * M.t ^ p.2) = M.u ^ (p.1 + p.2) * M.t ^ (-p.1)
  rw [map_mul, map_zpow, map_zpow, hh, hv,
    (M.commute_axes.symm.inv_right).mul_zpow, zpow_add]
  rw [show (M.t⁻¹) ^ p.1 = M.t ^ (-p.1) by group]
  rw [mul_assoc (M.u ^ p.1), (M.commute_axes.zpow_zpow (-p.1) p.2).eq, ← mul_assoc]

theorem rotate_pow_shift (k : ℕ) (p : ℤ × ℤ) :
    M.r ^ k * M.shift p * (M.r ^ k)⁻¹ = M.shift ((hexRotationPow k).vec p) := by
  induction k with
  | zero => simp [hexRotationPow, HexCoordinateChange.ident]
  | succ k ih =>
    calc
      M.r ^ (k + 1) * M.shift p * (M.r ^ (k + 1))⁻¹ =
          M.r * (M.r ^ k * M.shift p * (M.r ^ k)⁻¹) * M.r⁻¹ := by rw [pow_succ']; group
      _ = M.shift ((hexRotationPow (k + 1)).vec p) := by rw [ih, M.rotate_shift]; rfl

def motion (p : ℤ × ℤ) (k : ℕ) : Γ := M.shift p * M.r ^ k

theorem shift_motion_conj (p q : ℤ × ℤ) (k : ℕ) :
    M.shift q * M.motion p k * (M.shift q)⁻¹ =
      M.motion (p + (q - (hexRotationPow k).vec q)) k := by
  calc
    _ = M.shift q * M.shift p * (M.r ^ k * (M.shift q)⁻¹ * (M.r ^ k)⁻¹) * M.r ^ k := by
      dsimp [motion]
      group
    _ = M.shift q * M.shift p * (M.shift ((hexRotationPow k).vec q))⁻¹ * M.r ^ k := by
      have hh : (MulAut.conj (M.r ^ k)) (M.shift q) = M.shift ((hexRotationPow k).vec q) :=
        M.rotate_pow_shift k q
      have hInv : M.r ^ k * (M.shift q)⁻¹ * (M.r ^ k)⁻¹ =
          (M.shift ((hexRotationPow k).vec q))⁻¹ := by
        change (MulAut.conj (M.r ^ k)) (M.shift q)⁻¹ = _
        rw [map_inv, hh]
      rw [hInv]
    _ = M.motion (p + (q - (hexRotationPow k).vec q)) k := by
      rw [motion, sub_eq_add_neg, ← add_assoc, add_comm p, M.shift_add, M.shift_add, M.shift_neg]

theorem motion_mul (p q : ℤ × ℤ) (k l : ℕ) :
    M.motion p k * M.motion q l = M.motion (p + (hexRotationPow k).vec q) (k + l) := by
  calc
    _ = M.shift p * (M.r ^ k * M.shift q * (M.r ^ k)⁻¹) * (M.r ^ k * M.r ^ l) := by
      dsimp [motion]
      group
    _ = _ := by rw [M.rotate_pow_shift, ← M.shift_add, ← pow_add]; rfl

theorem motion_mod (p : ℤ × ℤ) (k : ℕ) : M.motion p k = M.motion p (k % 6) := by
  dsimp [motion]
  congr 1
  calc
    M.r ^ k = M.r ^ (k % 6 + 6 * (k / 6)) := congrArg (fun n : ℕ => M.r ^ n)
      (Nat.mod_add_div k 6).symm
    _ = M.r ^ (k % 6) := by rw [pow_add, pow_mul, M.hr, one_pow, mul_one]

theorem motion_inv (p : ℤ × ℤ) (k : ℕ) (hk : k ≤ 6) :
    (M.motion p k)⁻¹ = M.motion (-((hexRotationPow (6 - k)).vec p)) (6 - k) := by
  have he : M.r ^ k * M.r ^ (6 - k) = 1 := by rw [← pow_add, Nat.add_sub_of_le hk, M.hr]
  have hi : (M.r ^ k)⁻¹ = M.r ^ (6 - k) := by
    calc
      (M.r ^ k)⁻¹ = (M.r ^ k)⁻¹ * (M.r ^ k * M.r ^ (6 - k)) := by rw [he, mul_one]
      _ = M.r ^ (6 - k) := by group
  rw [motion, mul_inv_rev, hi, motion, M.shift_neg, ← M.rotate_pow_shift]
  group

@[simp] theorem motion_phase_zero (p : ℤ × ℤ) : M.motion p 0 = M.shift p := by simp [motion]

@[simp] theorem motion_point_zero (k : ℕ) : M.motion 0 k = M.r ^ k := by simp [motion]

theorem vertex_motion : M.n = M.motion (0, 1) 4 := by
  have hr' : M.r ^ (3 : ℕ) * M.r ^ (4 : ℕ) = M.r := by
    rw [← pow_add, show (3 : ℕ) + 4 = 6 + 1 by rfl, pow_add, M.hr, one_mul, pow_one]
  change M.s * M.r = M.shift (0, 1) * M.r ^ (4 : ℕ)
  simp only [shift, zpow_zero, zpow_one, one_mul, hexVertical]
  rw [mul_assoc, hr']

theorem reverse_motion : M.s = M.motion (0, 1) 3 := by
  change M.s = M.shift (0, 1) * M.r ^ (3 : ℕ)
  simp only [shift, zpow_zero, zpow_one, one_mul, hexVertical]
  rw [mul_assoc, ← pow_add, show (3 : ℕ) + 3 = 6 by rfl, M.hr, mul_one]

end HexMotionGenerators

theorem hexRotateVec_pow_two (x y : ℤ) : (hexRotationPow 2).vec (x, y) = (y, -x - y) := by
  apply Prod.ext <;> dsimp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident,
    hexRotation, hexRotateVec] <;> omega

theorem hexRotateVec_pow_three (x y : ℤ) : (hexRotationPow 3).vec (x, y) = (-x, -y) := by
  apply Prod.ext <;> dsimp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident,
    hexRotation, hexRotateVec] <;> omega

theorem hex_centers_phase_one (p : ℤ × ℤ) :
    ∃ q, p = q - (hexRotationPow 1).vec q := by
  obtain ⟨x, y⟩ := p
  refine ⟨(x + y, -x), ?_⟩
  apply Prod.ext <;> dsimp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident,
    hexRotation, hexRotateVec] <;> omega

theorem hex_centers_phase_two (p : ℤ × ℤ) :
    ∃ q, p = 0 + (q - (hexRotationPow 2).vec q) ∨
      p = (0, 1) + (q - (hexRotationPow 2).vec q) ∨
      p = (-1, 1) + (q - (hexRotationPow 2).vec q) := by
  obtain ⟨x, y⟩ := p
  let m := (y - x) / 3
  by_cases h0 : (y - x) % 3 = 0
  · refine ⟨(x + m, m), Or.inl ?_⟩
    rw [hexRotateVec_pow_two]
    apply Prod.ext <;> dsimp [m] <;> omega
  · by_cases h1 : (y - x) % 3 = 1
    · refine ⟨(x + m, m), Or.inr (Or.inl ?_)⟩
      rw [hexRotateVec_pow_two]
      apply Prod.ext <;> dsimp [m] <;> omega
    · refine ⟨(x + m + 1, m), Or.inr (Or.inr ?_)⟩
      rw [hexRotateVec_pow_two]
      apply Prod.ext <;> dsimp [m] <;> omega

theorem hex_centers_phase_three (p : ℤ × ℤ) :
    ∃ q, p = 0 + (q - (hexRotationPow 3).vec q) ∨
      p = (0, 1) + (q - (hexRotationPow 3).vec q) ∨
      p = (1, 0) + (q - (hexRotationPow 3).vec q) ∨
      p = (1, -1) + (q - (hexRotationPow 3).vec q) := by
  obtain ⟨x, y⟩ := p
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · refine ⟨(x / 2, y / 2), Or.inl ?_⟩
    rw [hexRotateVec_pow_three]
    apply Prod.ext <;> dsimp <;> omega
  · refine ⟨(x / 2, y / 2), Or.inr (Or.inl ?_)⟩
    rw [hexRotateVec_pow_three]
    apply Prod.ext <;> dsimp <;> omega
  · refine ⟨(x / 2, y / 2), Or.inr (Or.inr (Or.inl ?_))⟩
    rw [hexRotateVec_pow_three]
    apply Prod.ext <;> dsimp <;> omega
  · refine ⟨(x / 2, y / 2 + 1), Or.inr (Or.inr (Or.inr ?_))⟩
    rw [hexRotateVec_pow_three]
    apply Prod.ext <;> dsimp <;> omega

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
