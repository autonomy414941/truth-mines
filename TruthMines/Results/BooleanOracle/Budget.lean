-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Reference

/-!
# Discharging the aggregate approximation hypothesis

All tests at all boundaries are included. The resulting hypothesis is a
numerical inequality involving just the parameters and the dimensions.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle
open Finset Switch
open scoped BigOperators
noncomputable section

/-- Upper bound on the certificate widths used by the switching argument. -/
def width (J T k : ℕ) := (T+1)^(2*J+1+1) * k

/-- Degree for k bits of accuracy in the switching step. -/
def cutoff (J T k : ℕ) := degree (price (width J T k)) (width J T k) (2*J+1)

/-- Number of ports, including location bits and existential checks. -/
def portCount (N h q W : ℕ) := (N+h*2)*W + (N+h*2)*W + q

/-- One plus the sum of the worst-case coefficients of the absolute errors. -/
def scale (J T R d N h q : ℕ) :=
  (J+1)*(q+h)*(d*layers d T R J + 1 + 2*N) + 1

/-- Squared accuracy times the spectral cost. -/
def expense (J T R k N h q W : ℕ) :=
  amp (portCount N h q W) (price (width J T k)) (2*J+1) *
    scale J T R (cutoff J T k) N h q ^ 2

def exceptions (J T R k : ℕ) :=
  limit (cutoff J T k) T R (layers (cutoff J T k) T R J)

lemma cutoff_pos (J T : ℕ) {k : ℕ} (hk : 0 < k) : 0 < cutoff J T k := by
  unfold cutoff degree width
  positivity

lemma layers_mono (d T R : ℕ) : Monotone (layers d T R) := by
  exact monotone_nat_of_le_succ (fun n ↦ by simp only [layers]; omega)

variable {I H Q L : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype Q] [Fintype L] [DecidableEq L]
  {J T R d k : ℕ} {r : H → ℕ}
  {C : Checks I H (Cube L) Q} {G : Headers I H (Cube L) Q}

lemma scale_suffices {ε : ℝ} (he : 0 ≤ ε)
    (hs : (scale J T R d (Fintype.card I) (Fintype.card H) (Fintype.card Q) : ℝ) * ε ≤ 1)
    (h : ∀ j : Test J Q H, ∃ p : WordMap I H (Cube L) → ℝ,
      LocalSum (fun _ : Cell I H ↦ Cube L) d p ∧
      (𝔼 z, |p z - probe r C (compose C G) j z|) ≤ ε) :
    Fits J d T R r C (compose C G) := by
  choose p hp he' using h
  refine ⟨p,hp,?_⟩
  let N := Fintype.card I
  let B := d * layers d T R J + 1 + 2*N
  have h1 (j : Test J Q H) :
      ((d * layers d T R j.1.val : ℕ) : ℝ) + 1 + 2 * Fintype.card I ≤ (B : ℝ) := by
    have hl := layers_mono d T R (Nat.le_of_lt_succ j.1.isLt)
    have hh : d*layers d T R j.1.val + 1 + 2*N ≤ B :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left d hl) 1) (2*N)
    exact_mod_cast hh
  have hc : Fintype.card (Test J Q H) * B ≤
      scale J T R d (Fintype.card I) (Fintype.card H) (Fintype.card Q) := by
    simp only [Test, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,scale,B,N]
    exact Nat.le_succ _
  refine le_trans (sum_le_card_nsmul univ _ ((B:ℝ) * ε) ?_) ?_
  · intro j _
    exact mul_le_mul (h1 j) (he' j) (expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  · rw [card_univ, nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      (Fintype.card (Test J Q H) : ℝ)*B ≤
        scale J T R d (Fintype.card I) (Fintype.card H) (Fintype.card Q)) he).trans hs

lemma port_count (I H W Q : Type) [Fintype I] [Fintype H] [Fintype W] [Fintype Q] :
    Fintype.card (Wires.Port I H W Q) =
      portCount (Fintype.card I) (Fintype.card H) (Fintype.card Q) (Fintype.card W) := by
  simp [Wires.Port,Wires.Bundle,Addr,Cell,portCount,Fintype.card_prod]

theorem short_fits (hu : Short T C G) (r : H → ℕ) (hk : Fintype.card L ≤ k)
    (hb : expense J T R k (Fintype.card I) (Fintype.card H) (Fintype.card Q)
      (Fintype.card (Cube L)) ≤ 2^k) :
    Fits J (cutoff J T k) T R r C (compose C G) := by
  let s := scale J T R (cutoff J T k) (Fintype.card I) (Fintype.card H) (Fintype.card Q)
  have hs : 0 < (s : ℝ) := by unfold s scale; positivity
  refine scale_suffices (ε := 1 / (s : ℝ)) (by positivity) ?_ (fun j ↦ ?_)
  · change (s:ℝ) * (1/s) ≤ 1
    rw [one_div,mul_inv_cancel₀ hs.ne']
  · refine Wires.probe_approx (K := width J T k) (R := price (width J T k))
      hu r j hk le_rfl le_rfl (by positivity) ?_
    rw [port_count,← mul_div_assoc,mul_one,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    unfold expense at hb
    exact_mod_cast hb

end
end TruthMines.Results.BooleanOracle
