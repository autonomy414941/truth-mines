/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! # Finite Harnack chains along genuine straight segments

A uniformly bounded segment length and a positive step radius
give a fixed number of subdivisions independent of the positive
field being compared.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem uniform_segment_ratio {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {r D K:ℝ}(hr:0<r)(hD:0≤D)(hK:1≤K):
    ∃C≥1,∀(P:Set E)(u:E→ℝ)(a b:E),dist a b≤D→
      (∀s∈Icc (0:ℝ) 1,a+s•(b-a)∈P)→
      (∀x∈P,∀y∈P,dist x y≤r→u x/K≤u y∧u y≤K*u x)→
      u a≤C*u b∧u b≤C*u a:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (D/r)
  have hn':0<(n:ℝ):=(div_nonneg hD hr.le).trans_lt hn
  have hn0:0<n:=by exact_mod_cast hn'
  have hNr:D≤(n:ℝ)*r:=((div_lt_iff₀ hr).mp hn).le
  have hK0:0<K:=zero_lt_one.trans_le hK
  refine ⟨K^n,one_le_pow₀ hK,?_⟩
  intro P u a b hab hseg H
  let z (j:ℕ):E:=a+((j:ℝ)/(n:ℝ))•(b-a)
  have z0:z 0=a:=by simp [z]
  have zn:z n=b:=by simp [z,hn'.ne',add_sub_cancel]
  have hz(j:ℕ)(hj:j≤n):z j∈P:=by
    have h:(j:ℝ)≤n:=by exact_mod_cast hj
    exact hseg _ ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,(div_le_one hn').mpr h⟩
  have step(j:ℕ):dist (z j) (z (j+1))≤r:=by
    have E:z (j+1)-z j=(1/(n:ℝ))•(b-a):=by
      unfold z
      rw [add_sub_add_left_eq_sub,←sub_smul]
      congr 1
      push_cast
      field_simp [hn'.ne']
      ring
    rw [dist_comm,dist_eq_norm,E,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ←dist_eq_norm,dist_comm]
    have Hb:dist a b/(n:ℝ)≤r:=(div_le_iff₀ hn').mpr (by nlinarith)
    simpa only [one_div,mul_comm,mul_one,div_eq_mul_inv] using Hb
  have hchain:∀j≤n,u a≤K^j*u (z j)∧u (z j)≤K^j*u a:=by
    intro j
    induction j with
    | zero =>
      intro _
      simp [z0]
    | succ j ih =>
      intro hj
      have h:=Nat.le_of_succ_le hj
      obtain ⟨lo,hi⟩:=ih h
      obtain ⟨l,h'⟩:=H (z j) (hz j h) (z (j+1)) (hz _ hj) (step j)
      have l':u (z j)≤K*u (z (j+1)):=by
        have E: u (z j) ≤ u (z (j+1))*K:=(div_le_iff₀ hK0).mp l
        simpa [mul_comm] using E
      constructor
      · calc
          _≤K^j*u (z j):=lo
          _≤K^j*(K*u (z (j+1))):=mul_le_mul_of_nonneg_left l' (pow_nonneg hK0.le _)
          _=K^(j+1)*u (z (j+1)):=by rw [pow_succ,mul_assoc]
      · calc
          _≤K*u (z j):=h'
          _≤K*(K^j*u a):=mul_le_mul_of_nonneg_left hi hK0.le
          _=K^(j+1)*u a:=by rw [pow_succ'];ring
  simpa only [zn] using hchain n le_rfl

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
