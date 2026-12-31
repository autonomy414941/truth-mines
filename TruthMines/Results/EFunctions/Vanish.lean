module

public import TruthMines.Results.EFunctions.Gain

/-!
# Exact vanishing on a minimal system

One auxiliary polynomial suffices for all rational observations with
integral coordinates, at each sufficiently large scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Filter Finset
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers integer_small)

variable {L : Type} [Fintype L] {d B : ℕ} {A : Matrix (Fin d) (Fin d) Poly}
    {g : Poly} {f : L → Test (Fin d)} {w : L → ℕ} {u : Fin d → L}

theorem Minimal.vanish (hm : Minimal (Connection.coordinates g A) f w u B)
    (hg : g.eval 1 ≠ 0) (hc : Compatible (Connection.coordinates g A) f w)
    (hf : ∀ l p, Arithmetic (f l p)) {F : ℝ} (hF : 0 ≤ F) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ t : ℕ in atTop, ∀ (y : Fin d → ℚ) (z : L → ℂ),
      (∀ i, y i ∈ integers) → Represents f z y →
      (∀ l, (t : ℝ)^(R*t*B) * ‖z l‖ ≤ F * (t : ℝ)^(R*t*w l)) → y = 0 := by
  obtain ⟨M,hM⟩ := stepDegree_exists g A
  obtain ⟨R,N,K,hR,hrows,hk,hroom⟩ := budget hm.cheap (2*M+2)
  let J := K+1
  let D := N+J*M
  let U := ord (testDet f unitFrame u)
  have he : D+(M+2)*J < R*B := by
    rw [show D+(M+2)*J = N+(2*M+2)*(K+1) by unfold D J; ring]
    exact hroom
  have hn : N < R*B := (Nat.le_add_right _ _).trans_lt hroom
  have hg' : g ≠ 0 := by intro hz; simp [hz] at hg
  obtain ⟨Z,hZ⟩ := zero_estimate hg' hc hm.optimal.ne (hm.high hn) hk U
  obtain ⟨L₀,hL,haux⟩ := auxiliary hm.optimal hf (R := R) (N := N) (by simpa)
  obtain ⟨e,H,he',hH,hi,hs⟩ := poly_data (factors g A)
  obtain ⟨G,hG,hg₁⟩ := growth hf
  let P := ((Fintype.card (Fin d) : ℝ)+1)*H
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by simp) hH
  have hgain := gain he e U (mul_nonneg (Nat.cast_nonneg (Fintype.card L)) hF) hL hG hp
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_gt_atTop Z, eventually_gt_atTop d, hgain] with t ht ht' ht''
  intro y z hy hz hwidth
  have ht0 : 0 < t := by omega
  obtain ⟨p,hp',hdeg,hint,hsmall,hv⟩ := haux t ht0
  obtain ⟨hw,hw'⟩ := hZ ht hp' hdeg hv
  apply ordinary_span hg hw hw'
  intro k hk'
  have hkt : k ≤ J*t := by unfold J; rw [add_mul,one_mul]; omega
  have hD : N*t + k*M ≤ D*t := by
    unfold D
    rw [add_mul, mul_right_comm J M]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkt) _
  let Q := (D+1)*t
  have hQ : N*t + k*M < Q := by unfold Q; rw [add_mul,one_mul]; omega
  have hsm := hsmall.iterate hs hM hH (by positivity) hdeg hQ
  rw [mul_right_comm _ ((Q:ℝ)^(M+1)) H] at hsm
  have h₁ := hz.small hf hg₁ ht0 hG (by positivity) hF (by positivity) hsm (hc.iterate hv k) hwidth
  let a := ((D*t)! : ℚ) * ↑(e^k : ℕ)
  let q := (Connection.coordinates g A).op^[k] p
  have h₂ : ‖a * (atOne q ⬝ᵥ y)‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (t:ℝ)^(R*t*B) by positivity)
    rw [norm_mul, mul_one, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg a)).trans_lt (ht'' k hkt)
  have h₃ : DegreeBound q (D*t) := fun i => (hM.iterate hdeg k i).trans hD
  have h₄ : a * (atOne q ⬝ᵥ y) ∈ integers := (hint.iterate hi k).dot h₃ hy
  exact (mul_eq_zero.mp (integer_small h₄ h₂)).resolve_left (by unfold a; positivity)

end TruthMines.EFunctions
