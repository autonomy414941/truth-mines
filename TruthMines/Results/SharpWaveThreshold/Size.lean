/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Growth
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

def Size (f : ℕ → ℝ) : Prop := ∃ A : ℝ, 1 ≤ A ∧ ∀ j, |f j| ≤ A^(j+1)

def Frequency (β : ℝ) (n : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, |n j| ≤ C*2^j*((j:ℝ)+1)^β

variable {β : ℝ} {p n : ℕ → ℝ} {S : Windows}

theorem Size.of_le (h : Size n) (hp : ∀ j, |p j| ≤ |n j|) : Size p := by
  obtain ⟨A,hA,hn⟩ := h
  exact ⟨A,hA,fun j => (hp j).trans (hn j)⟩

theorem Size.mul (h : Size p) (h' : Size n) : Size (p*n) := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨C,hC,hn⟩ := h'
  have ha : 0 < A := by linarith
  refine ⟨A*C,one_le_mul_of_one_le_of_one_le hA hC,fun j => ?_⟩
  rw [Pi.mul_apply,abs_mul,mul_pow]
  exact mul_le_mul (hp j) (hn j) (abs_nonneg _) (by positivity)

theorem Size.constant (c : ℝ) : Size (fun _ => c) := by
  refine ⟨1+|c|,by linarith [abs_nonneg c],fun j => ?_⟩
  rw [pow_succ]
  apply le_trans (show |c| ≤ 1+|c| by linarith)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [abs_nonneg c]))

theorem Size.step (h : Size n) : Size (fun j => n (j+1)) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A^2,one_le_pow₀ hA,fun j => (h (j+1)).trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ hA (by omega)

theorem Size.pow (h : Size n) (k : ℕ) : Size (fun j => (n j)^k) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A^k,one_le_pow₀ hA,fun j => ?_⟩
  rw [abs_pow,← pow_mul,mul_comm k, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h j) k

theorem Size.bound (h : Size n) (S : Windows) :
    Bound S 1 (fun j _ => n j) := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨fun _ => zero_le_one,A,hA,fun j r _ => by simpa using h j⟩

theorem Size.modest (h : Size n) (S : Windows) :
    Modest S (fun j _ => n j) := by
  refine ⟨fun _ => contDiff_const,fun k => ?_⟩
  cases k with
  | zero => exact (h.bound S).congr fun j r _ => by simp [jet]
  | succ k => exact (Bound.constant S 0).congr fun j r _ => by simp [jet,iteratedDeriv_const]

theorem modest_const (S : Windows) (c : ℝ) : Modest S (fun _ _ => c) :=
  (Size.constant c).modest S

theorem Frequency.zero (β : ℝ) : Frequency β 0 :=
  ⟨1,le_rfl,fun j => by simp; positivity⟩

theorem Frequency.of_le (h : Frequency β n) (hp : ∀ j, |p j| ≤ |n j|) : Frequency β p := by
  obtain ⟨A,hA,hn⟩ := h
  exact ⟨A,hA,fun j => (hp j).trans (hn j)⟩

theorem Frequency.sub (h : Frequency β p) (h' : Frequency β n) : Frequency β (p-n) := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨C,hC,hn⟩ := h'
  refine ⟨A+C,by linarith,fun j => (abs_sub _ _).trans ?_⟩
  linarith only [hp j,hn j]

theorem Frequency.step (h : Frequency β n) (hb : 0 ≤ β) :
    Frequency β (fun j => n (j+1)) := by
  obtain ⟨A,hA,hn⟩ := h
  have ha : 0 < A := by linarith
  refine ⟨2*A*2^β,one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_rpow (by norm_num) hb),fun j => (hn (j+1)).trans ?_⟩
  have h1 : (↑(j+1:ℕ)+1:ℝ)^β ≤ (2:ℝ)^β * ((j:ℝ)+1)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    gcongr; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) j)]
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A*2^j)]

theorem Frequency.size (h : Frequency β n) (hb : 0 ≤ β) : Size n := by
  obtain ⟨A,hA,hn⟩ := h
  have ha : 0 < A := by linarith
  have h2 : 1 ≤ (2:ℝ)^β := one_le_rpow (by norm_num) hb
  refine ⟨A*2*2^β,one_le_mul_of_one_le_of_one_le (by linarith) h2,fun j => (hn j).trans ?_⟩
  have he : (j:ℝ)+1 ≤ 2^(j+1) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [mul_pow, mul_pow]
  have hh : ((j:ℝ)+1)^β ≤ ((2:ℝ)^β)^(j+1) := by
    rw [← rpow_mul_natCast (by norm_num), mul_comm, rpow_natCast_mul (by norm_num)]
    exact rpow_le_rpow (by positivity) he hb
  gcongr
  · exact le_self_pow₀ hA (by omega)
  · norm_num
  · omega

theorem Bound.step {f : Family} (h : Bound S 1 f) :
    Bound (fun j => S (j+1)) 1 (fun j => f (j+1)) := by
  obtain ⟨A,hA,hf⟩ := h.bound
  refine ⟨fun _ => zero_le_one,A^2,one_le_pow₀ hA,fun j t ht => (hf (j+1) t ht).trans ?_⟩
  simp only [Pi.one_apply,mul_one,← pow_mul]
  exact pow_le_pow_right₀ hA (by omega)

theorem Growth.step {f : Family} (h : Modest S f) :
    Modest (fun j => S (j+1)) (fun j => f (j+1)) :=
  ⟨fun j => h.smooth (j+1),fun k => (h.jets k).step⟩

namespace Data

variable (m : Data β)

theorem n_freq : Frequency β m.n := by
  refine ⟨1+2*m.c*10^12,by linarith [m.pos],fun j => ?_⟩
  have h := m.n_size j
  unfold level at h
  rw [abs_of_pos ((m.B_pos j).trans_le (m.tuned j).size)]
  linarith only [h,show 0 ≤ (2:ℝ)^j*((j:ℝ)+1)^β by positivity]

theorem p_freq : Frequency β m.p := by
  obtain ⟨A,hA,hn⟩ := m.n_freq
  refine ⟨3*A,by linarith,fun j => ?_⟩
  obtain ⟨h,h'⟩ := (m.tuned j).ratio
  rw [abs_of_pos (((m.B_pos j).trans_le (m.tuned j).size).trans_le h)]
  linarith [hn j,le_abs_self (m.n j)]

theorem inv_size (hb : 0 ≤ β) : Size (fun j => 2/m.e j) := by
  refine ((Size.constant 2000000).mul (m.n_freq.size hb)).of_le fun j => ?_
  have h := (m.B_pos j).trans_le (m.tuned j).size
  rw [abs_of_pos (div_pos (by norm_num) (m.e_pos _)),Pi.mul_apply,
    abs_of_pos (by positivity : 0 < 2000000*m.n j), Mesh.e, div_le_iff₀ (by
      linarith [m.width j])]
  linarith [mul_le_mul_of_nonneg_right (m.tuned j).size (m.width j).le,m.span j,level_big j]

end Data

end TruthMines.Results.SharpWaveThreshold
