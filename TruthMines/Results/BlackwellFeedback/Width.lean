module

public import TruthMines.Results.BlackwellFeedback.Step

/-!
# Choosing a block size

The two reply alphabets have fixed dimension once the list bound
has been chosen. For every starting code length we can take a
multiple large enough to fit both the index and answer alphabets
into the reserved space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

private theorem sq_pow {v : ℕ} (h : 4 ≤ v) : v^2 ≤ 2^v := by
  induction h with
  | refl => decide
  | @step n hn ih =>
    change 4 ≤ n at hn
    rw [pow_succ (2:ℕ) n,Nat.succ_eq_add_one]
    nlinarith

theorem width_at {l D : ℕ} (M : ℕ) (hl : 0 < l) (hd : 0 < D) :
    ∃ t : ℕ, l ∣ t ∧ D ≤ t ∧ M*t+1 ≤ 2^t ∧ (M*t)^D ≤ 2^t := by
  let v := l*(M*D+4)
  have hv : M*D+4 ≤ v := Nat.le_mul_of_pos_left _ hl
  have he : M*(v*D)+1 ≤ 2^v := by
    refine le_trans ?_ (sq_pow (by omega))
    nlinarith only [hv,Nat.zero_le (M*D),Nat.mul_le_mul_right v hv]
  have hv' : v ≤ v*D := Nat.le_mul_of_pos_right _ hd
  refine ⟨v*D,dvd_mul_of_dvd_left (dvd_mul_right ..) _,Nat.le_mul_of_pos_left _ (by omega),
    he.trans (Nat.pow_le_pow_right (by decide) hv'),?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

theorem width {l D : ℕ} (hl : 0 < l) (hd : 0 < D) :
    ∃ t : ℕ, l ∣ t ∧ D ≤ t ∧ 3*(100000000*t)+1 ≤ 2^t ∧
      (3*(100000000*t))^D ≤ 2^t := by
  simpa only [mul_assoc] using width_at (3*100000000) hl hd

def Realized (r : ℝ) : Prop :=
  ∃ l a : ℕ, 0 < l ∧ 0 < a ∧ r*l*log 2 ≤ log a ∧ Exact (Fin a) l

theorem start : Realized 0.5 := by
  have hx : Exact (Fin 2) (2*1) := Exact.small (by simp)
  exact ⟨2,2,by decide,by decide,by push_cast; norm_num,hx⟩

theorem Realized.boost {r s : ℝ} (hr : Realized r) (d : ℕ)
    (h : Step r s ((d:ℝ)/1000)) : Realized s := by
  obtain ⟨l,a,hl,ha,hr,hx⟩ := hr
  let : NeZero a := ⟨ha.ne'⟩
  have hd : d ≤ 2000 := by
    have hh := h.half
    have ht : (d : ℝ) ≤ 2000 := by linarith
    exact_mod_cast ht
  have hD : 0 < limitSize * limitSize := by decide
  obtain ⟨t,ht,htD,ht₁,ht₂⟩ := width hl hD
  obtain ⟨j,hj⟩ := ht
  let m := 100000000*t
  have hm : 0 < m := Nat.mul_pos (by decide) (hD.trans_le htD)
  let : NeZero (3*m) := ⟨(Nat.mul_pos (by decide) hm).ne'⟩
  let b := (2000-d)*100000*j
  let C := Word (Fin a) b
  let k := b*l
  have hk : (k : ℝ) = (2-(d:ℝ)/1000)*m := by
    unfold k b m
    rw [hj,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd]
    push_cast
    ring
  have hc : r*k*log 2 ≤ log (Fintype.card C) := by
    simp only [C,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,k,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) b)]
  have he := construct (m := m) (hx.repeat b) ht₂ htD (fun _ hi ↦ h.enough hm hk hc hi)
  let : Nonempty (Source m) := source_nonempty m
  have hn := Fintype.card_pos (α := Source m)
  let : NeZero (Fintype.card (Source m)) := ⟨hn.ne'⟩
  exact ⟨_,_,by omega,hn,h.yield_rate rfl hk ht₁,
    he.relabel (Fintype.equivFin (Source m)).symm.toEmbedding⟩


end TruthMines.BMC.Feedback
