module

public import TruthMines.Results.GeometricFractions.Pade
public import TruthMines.Results.GeometricFractions.UnitScale

/-!
# Uniformly short relations on a sequence

The entries of the sequence have controlled height relative to the
scale of evaluation. Simultaneous Padé approximation then shortens
a moving relation without losing any of its exact zeros late in the
sequence. A specified coordinate nonzero at the origin stays nonzero
as a polynomial, and identically zero coordinates remain zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.SparseFractions TruthMines.GeometricFractions Asymptotics
open scoped PowerSeries
variable {V K : Type} [Fintype V] [Field K] {z : ℕ → K} {w : ℕ → V → K} {B : ℕ}

def pairing (a : V → K) (P : V → K[X]) (x : K) := ∑ j, a j * (P j).eval x

structure Shortens (z : ℕ → K) (w : ℕ → V → K) (B : ℕ) : Prop where
  avoids : ∀ P : K[X], P ≠ 0 → ∀ᶠ n in atTop, P.eval (z n) ≠ 0
  cut : ∀ (P : V → K[X]) (i : V), (P i).eval 0 ≠ 0 →
    ∃ R : V → K[X], (∀ j, (R j).natDegree ≤ B) ∧ R i ≠ 0 ∧
      (∀ j, P j = 0 → R j = 0) ∧
      ∀ᶠ n in atTop, pairing (w n) P (z n) = 0 → pairing (w n) R (z n) = 0

theorem short_pade (P : V → K[X]) (i : V) (hi : (P i).eval 0 ≠ 0) (C : ℕ) :
    ∃ R : V → K[X], Pade (fun j => (P j : K⟦X⟧)) C R ∧
      (∀ j, (R j).natDegree ≤ Fintype.card V * C) ∧ R i ≠ 0 ∧
      (∀ j, P j = 0 → R j = 0) := by
  let W (j : V) : K[X] := if i = j then 1 else 0
  have he : ∑ j, (W j : K⟦X⟧) * (P j : K⟦X⟧) = P i := by
    rw [sum_eq_single i (by intro j _ hj; simp [W,Ne.symm hj]) (by simp)]
    simp [W]
  have hc : PowerSeries.coeff 0 (P i : K⟦X⟧) ≠ 0 := by
    rwa [Polynomial.coeff_coe,Polynomial.coeff_zero_eq_eval_zero]
  have ho : PowerSeries.order (P i : K⟦X⟧) = 0 :=
    nonpos_iff_eq_zero.mp (by simpa using PowerSeries.order_le 0 hc)
  have hn : ∑ j, (W j : K⟦X⟧) * (P j : K⟦X⟧) ≠ 0 :=
    he.symm ▸ fun hz => hc (by rw [hz,map_zero])
  obtain ⟨R,hp,hb,hz,hr⟩ := pade_pair hn C
  rw [he,ho] at hb
  refine ⟨R,hp,by simpa using hb,?_,fun j hj => hz j (by simp [hj])⟩
  simpa [W,ite_mul] using hr

variable {a : ℤ} {r : Root a K} {U : ℕ → ℝ} [CharZero K]

theorem keeps (hr : Generated r) (hu : UnitScale r z U)
    (hs : Tendsto (fun n => r.σ (z n)) atTop (𝓝 0))
    (hb : ∀ j, Control r (fun n => U n ^ B) (fun n => w n j))
    {P R : V → K[X]} (hp : Pade (fun j => (P j : K⟦X⟧)) (2*B) R) :
    ∀ᶠ n in atTop, pairing (w n) P (z n) = 0 → pairing (w n) R (z n) = 0 := by
  obtain ⟨D,Q,hR,hQ⟩ := hp
  let k := D+2*B+1
  let v (j : V) (n : ℕ) := r.σ (w n j) * (sample r.σ z (R j) n - sample r.σ z (Q*P j) n)
  have hv (j : V) : v j =O[atTop] fun n => U n ^ B * scale r.σ z k n := by
    have hg : GeometricFractions.Agree k ((Q * P j : K[X]) : K⟦X⟧) (R j) := by
      rw [Polynomial.coe_mul]
      exact hQ j
    exact (hb j).bound.mul ((Near.of_agree hs hg).2.2.neg_left.congr_left fun n => by ring)
  have hc : Control r (fun n => U n ^ (B+D))
      (fun n => pairing (w n) R (z n)) := by
    simp only [pairing,pow_add]
    exact Control.sum fun j _ => (hb j).mul (hu.poly hr (hR j))
  have he := IsBigO.sum (A := v) (s := univ) (fun j _ => hv j)
  have he' := he.abs_left.abs_right.mul (isBigO_refl (fun n => U n ^ (B+D)) atTop)
  filter_upwards [hc.zero_of_test (he'.trans_tendsto (hu.compare hs B D))] with n hn hm
  apply hn
  simp only [v,sample,Finset.sum_apply,mul_sub,sum_sub_distrib,Polynomial.eval_mul,← map_mul,
    ← map_sum,pairing]
  have heq : ∑ j, w n j * (Q.eval (z n) * (P j).eval (z n)) = 0 := by
    simp only [mul_left_comm (w n _),← mul_sum]
    exact mul_eq_zero_of_right _ hm
  rw [heq,map_zero,sub_zero]

theorem shorten (hr : Generated r) (hu : UnitScale r z U)
    (hs : Tendsto (fun n => r.σ (z n)) atTop (𝓝 0))
    (hb : ∀ j, Control r (fun n => U n ^ B) (fun n => w n j)) :
    Shortens z w (Fintype.card V * (2*B)) := by
  refine ⟨hu.avoids hs,?_⟩
  intro P i hi
  obtain ⟨R,hp,hd,hn,hz⟩ := short_pade P i hi (2*B)
  exact ⟨R,hd,hn,hz,keeps hr hu hs hb hp⟩

end TruthMines.DyadicFractions
