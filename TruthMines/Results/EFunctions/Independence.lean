module

public import TruthMines.Results.EFunctions.Determinant
public import TruthMines.Results.EFunctions.ScalarSize

/-!
# Independent values among derivatives of E-functions

We allow arbitrary singularities of the given system at 1. If all
derivative values were spanned by fewer than d of them, a nonzero
integral determinant of projected jets would be too small.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix PowerSeries Filter Finset
open scoped Nat

variable {d s : ℕ} {F : Fin d → Series} {g : Poly} {A : Matrix (Fin d) (Fin d) Poly}

private lemma choose_size (hl : s < d) (C : ℕ) :
    ∃ N R : ℕ, 2 ≤ N ∧ R + 1 = d*N ∧ (N+C+6)*s < R := by
  let N := (C+6)*s+2
  have hn : 2 ≤ N := by unfold N; omega
  have hh := Nat.mul_le_mul_right N hl
  rw [Nat.succ_mul] at hh
  refine ⟨N,d*N-1,hn,by omega,?_⟩
  rw [add_assoc,add_mul,mul_comm N]
  unfold N at *
  omega

private lemma scaled_actual {t N C R : ℕ} {q : ℚ} {x : ℂ}
    (hd : (↑((N*t)!) : ℝ) ≤ (t:ℝ)^((N+1)*t))
    (hq : ‖q‖ ≤ (t:ℝ)^(C*t)) (hx : (t:ℝ)^(R*t) * ‖x‖ ≤ (t:ℝ)^(5*t)) :
    (t:ℝ)^(R*t) * (‖(↑((N*t)!) : ℚ) * q‖ * ‖x‖) ≤ (t:ℝ)^((N+C+6)*t) := by
  rw [norm_mul, norm_nat, mul_left_comm]
  refine (mul_le_mul (mul_le_mul hd hq (norm_nonneg _) (by positivity)) hx
    (by positivity) (by positivity)).trans ?_
  rw [← pow_add,← pow_add, show (N+1)*t+C*t+5*t = (N+C+6)*t by ring]

theorem JetBasis.dimension (b : JetBasis F s)
    (hg : g ≠ 0) (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    (hi : LinearIndependent Poly F) (hp : ∃ p, testRow F p = 1) : d ≤ s := by
  by_contra! h
  let j : Fin s := ⟨0,b.positive hf hp⟩
  let f (a : Fin s × Fin d) := translate (b.form a.1) (F a.2)
  obtain ⟨C,hC⟩ := integral_jets (f := f) (fun a => hs.euler hg hf _ _) 3 (by decide)
  obtain ⟨N,R,hN,hR,hr⟩ := choose_size h C
  obtain ⟨L,U,hL,haux⟩ := scalar_auxiliary hg hs hf hi (Nat.zero_lt_of_lt h) hN hR
  obtain ⟨G,hG,hg'⟩ := growth (f := fun _ : Unit => testRow F) (fun _ => testRow_arithmetic hf)
  have he := height_gap (b.independent.ne_zero j) hr
  obtain ⟨t,ht,ht₁,ht₂,ht₃,ht₄,ht₅,ht₆,ht₇⟩ :=
    ((eventually_gt_atTop 0).and (hC.and (haux.and ((b.nonsingular hs hf).and
      ((projected_size N C d hL).and ((analytic_size U hL hG).and
        ((degree_factorial N).and he))))))).exists
  obtain ⟨q,hq,-,hq',hc⟩ := ht₁
  obtain ⟨p,hdeg,hint,hsm,hz,hW,hK⟩ := ht₂
  obtain ⟨u,hu,hm⟩ := ht₃ p hW hK
  apply ht₇.not_ge
  refine b.bound hf hm (q := (↑((N*t)!) : ℚ)*q) (mul_ne_zero (by positivity) hq)
    (by positivity) ?_ ?_ j
  · intro i l
    have hh := projection_height («φ» := b.form l) (n := u i) hf hint hdeg hsm (by positivity)
      (fun r m h => hc (l,r) m (h.trans (hu i)))
    rw [Fintype.card_fin] at hh
    exact ⟨hh.1,hh.2.trans (ht₄ _ (hu i))⟩
  · intro i
    exact scaled_actual ht₆ hq' (actual_jet hf hL hG hg' ht hsm hz (hu i) ht₅)

/-- A polynomially independent system of d E-functions containing 1 in
its polynomial span has d rationally independent derivative values at 1. -/
theorem derivative_independence (hg : g ≠ 0) (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    (hi : LinearIndependent Poly F) (hp : ∃ p, testRow F p = 1) :
    ∃ i : Fin d → Fin d × ℕ, LinearIndependent ℚ (derivativeValues F ∘ i) := by
  rcases select_basis F with h|⟨s,hl,⟨b⟩⟩
  · exact h
  · exact False.elim (hl.not_ge (b.dimension hg hs hf hi hp))

end TruthMines.EFunctions
