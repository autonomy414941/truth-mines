/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Frequencies
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

def level (j : ℕ) : ℝ := 10^12 * 2^j

theorem level_big (j : ℕ) : 10^12 ≤ level j :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem level_succ (j : ℕ) : level (j+1) = 2*level j := by
  unfold level; rw [pow_succ]; ring

variable {β : ℝ}

def Mesh.B (m : Mesh β) (j : ℕ) := level j / m.d j

theorem Mesh.B_pos (m : Mesh β) (j : ℕ) : 0 < m.B j :=
  div_pos (by unfold level; positivity) (m.width _)

theorem Mesh.span (m : Mesh β) (j : ℕ) : m.B j * m.d j = level j :=
  div_mul_cancel₀ _ (m.width _).ne'

theorem Mesh.B_next (m : Mesh β) (j : ℕ) : m.B (j+1) ≤ 4 * m.B j := by
  rw [B, level_succ, div_le_iff₀ (m.width _)]
  linarith only [m.span j, mul_le_mul_of_nonneg_left (m.comparable j).2 (m.B_pos j).le]

def Mesh.e (m : Mesh β) (j : ℕ) := m.d j / 1000000

theorem Mesh.e_pos (m : Mesh β) (j : ℕ) : 0 < m.e j :=
  div_pos (m.width j) (by norm_num)

theorem Mesh.s_pos (m : Mesh β) (j : ℕ) : 0 < m.s j := by
  linarith [m.thin j,m.width j]

theorem Mesh.decreasing (m : Mesh β) : StrictAnti m.s :=
  strictAnti_nat_of_succ_lt fun j => by rw [m.step j]; linarith [m.width j]

theorem Mesh.left_separation (m : Mesh β) (j : ℕ) :
    m.s (j+1)+m.e (j+1) < m.s j-m.e j := by
  unfold e
  rw [m.step]
  linarith [m.width j,(m.comparable j).1]

theorem Mesh.left_edge (m : Mesh β) : StrictAnti (fun j => m.s j - m.e j) :=
  strictAnti_nat_of_succ_lt fun j => by
    linarith [m.left_separation j,m.e_pos (j+1)]

theorem Mesh.right_edge (m : Mesh β) : StrictAnti (fun j => m.s j + m.e j) :=
  strictAnti_nat_of_succ_lt fun j => by
    linarith [m.left_separation j,m.e_pos j]

def Mesh.stage (m : Mesh β) (j : ℕ) :=
  Icc (m.s (j+1)-m.e (j+1)) (m.s j+m.e j)

def Mesh.room (m : Mesh β) (j : ℕ) :=
  Icc (m.s j-m.d j-m.d j/200000) (m.s j+m.d j/200000)

def Mesh.band (m : Mesh β) (j : ℕ) := Icc (m.s (j+1)) (m.s j)

def Mesh.seam (m : Mesh β) (j : ℕ) :=
  Icc (m.s (j+1)-m.e (j+1)) (m.s (j+1)+m.e (j+1))

theorem Mesh.inside (m : Mesh β) {t : ℝ} {j : ℕ} (ht : t ∈ m.stage j) :
    m.room j ∈ 𝓝 t := by
  obtain ⟨h,h'⟩ := ht
  unfold e at h h'
  rw [m.step j] at h
  apply Icc_mem_nhds <;> linarith [(m.comparable j).1,m.width j]

theorem Mesh.stage_pos (m : Mesh β) {t : ℝ} {j : ℕ} (ht : t ∈ m.stage j) :
    0 < t := by
  have h := ht.1
  unfold e at h
  linarith [m.thin (j+1),m.width (j+1)]

theorem Mesh.in_stage (m : Mesh β) (j : ℕ) : m.band j ⊆ m.stage j :=
  Icc_subset_Icc (sub_le_self _ (m.e_pos _).le) (le_add_of_nonneg_right (m.e_pos _).le)

theorem Mesh.both (m : Mesh β) {t : ℝ} {j : ℕ} (ht : t ∈ m.seam j) :
    t ∈ m.stage j ∧ t ∈ m.stage (j+1) :=
  ⟨⟨ht.1,ht.2.trans (m.right_edge (Nat.lt_succ_self j)).le⟩,
    ⟨(m.left_edge (Nat.lt_succ_self (j+1))).le.trans ht.1,ht.2⟩⟩

theorem Mesh.covers (m : Mesh β) {r : ℝ} (hr : 0 < r) (hr' : r < m.s 1) :
    ∃ j : ℕ, r ∈ m.band (j+1) := by
  classical
  have he : ∃ j, m.s (j+2) < r := by
    obtain ⟨k,hk⟩ := (m.limit.eventually (gt_mem_nhds hr)).exists
    exact ⟨k,(m.decreasing (show k < k+2 by omega)).trans hk⟩
  refine ⟨Nat.find he,(Nat.find_spec he).le,?_⟩
  by_contra! hn
  have hj : Nat.find he ≠ 0 := by
    intro ht
    rw [ht] at hn
    exact hr'.not_ge hn.le
  have hlt : Nat.find he - 1 < Nat.find he := by omega
  apply Nat.find_min he hlt
  rwa [show Nat.find he - 1 + 2 = Nat.find he+1 by omega]

/-- Frequencies and exact radial logarithmic derivatives over a common mesh. -/
structure Data (β : ℝ) extends Mesh β where
  p : ℕ → ℝ
  n : ℕ → ℝ
  a : ℕ → ℝ → ℝ
  tuned : ∀ j, Tuned (s j) (d j) (toMesh.B j) (p j) (n j)
  smooth : ∀ j, ContDiff ℝ ∞ (a j)
  slope : ∀ j, ∀ t ∈ toMesh.room j,
    HasDerivAt (a j) (Q (p j) (n j) t-(a j t)^2) t ∧
    toMesh.B j/200 ≤ a j t ∧ a j t ≤ 4*toMesh.B j ∧
    (t ≤ s j-9*d j/10 → toMesh.B j/2 ≤ a j t) ∧ (s j-d j/100000 ≤ t → a j t ≤ toMesh.B j/16)

theorem data_exists (hb : 3/2 < β) : Nonempty (Data β) := by
  obtain ⟨m⟩ := mesh_exists hb
  have hlarge (j : ℕ) : 10^12 ≤ m.B j*m.d j := by rw [m.span]; exact level_big j
  choose p n ht using fun j => tune (m.width j)
    (show m.d j ≤ m.s j by linarith [m.thin j,m.width j]) (m.small j) (m.B_pos j) (hlarge j)
  choose a ha he using fun j => (ht j).stage (m.width j) (m.thin j) (m.B_pos j) (hlarge j)
  exact ⟨⟨m,p,n,a,ht,ha,he⟩⟩

theorem Data.gap (m : Data β) {t : ℝ} {j : ℕ} (ht : t ∈ m.seam j) :
    m.B j/4 ≤ m.a j t - m.a (j+1) t := by
  obtain ⟨h1,h2⟩ := m.both ht
  have h3 := (m.slope _ _ (mem_of_mem_nhds (m.inside h1))).2.2.2.1
  have h4 := (m.slope _ _ (mem_of_mem_nhds (m.inside h2))).2.2.2.2
  obtain ⟨hl,hu⟩ := ht
  unfold Mesh.e at hl hu
  rw [m.step j] at hu
  linarith [m.B_next j, h3 (by linarith [(m.comparable j).1,m.width j]),
    h4 (by linarith [m.width (j+1)])]

theorem Data.n_size (m : Data β) (j : ℕ) :
    m.n j ≤ 2 * m.c * level j * ((j:ℝ)+1)^β := by
  have h0 := m.s_pos j
  have h1 := m.width j
  have h2 := m.pos
  have h3 : 0 < m.n j := (m.B_pos j).trans_le (m.tuned j).size
  have h4 := mul_le_mul_of_nonneg_right (m.tuned j).norm.2 (sq_nonneg (m.d j))
  have h5 : (m.n j)^2 ≤ (2*m.c*level j*((j:ℝ)+1)^β)^2 := by
    rw [← m.span j]
    linarith only [h4,mul_le_mul_of_nonneg_left (m.scale j) (sq_nonneg (m.n j)),
      mul_le_mul_of_nonneg_right h4
        (by positivity : 0 ≤ m.c^2 * (((j:ℝ)+1)^β)^2)]
  exact le_of_sq_le_sq h5 (by unfold level; positivity)

end TruthMines.Results.SharpWaveThreshold
