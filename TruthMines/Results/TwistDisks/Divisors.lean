module

public import TruthMines.Results.TwistDisks.Statement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Finite convolution identities with a coprimality condition -/

open ArithmeticFunction

theorem sum_pairs {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → ℕ → E) :
    (∑ q ∈ Icc 1 N, ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ r ∈ Icc 1 N, ∑ d ∈ Icc 1 (N/r), f r d := by
  rw [sum_sigma' (Icc 1 N) (fun q : ℕ => q.divisorsAntidiagonal)
    (fun _ (p : ℕ × ℕ) => f p.1 p.2), sum_sigma' (Icc 1 N) (fun r => Icc 1 (N/r)) f]
  refine sum_bij' (fun p _ => ⟨p.2.1,p.2.2⟩) (fun p _ => ⟨p.1*p.2,p.1,p.2⟩)
    ?_ ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨q,r,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hq,hQ⟩,rfl,_⟩ := h
    have hr := Nat.pos_of_mul_pos_right hq
    have hd := Nat.pos_of_mul_pos_left hq
    exact ⟨⟨hr,(Nat.le_mul_of_pos_right _ hd).trans hQ⟩,hd,
      (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩
  · rintro ⟨r,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hr,_⟩,hd,hN⟩ := h
    have hp : 0 < r*d := Nat.mul_pos hr hd
    exact ⟨⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hN⟩,trivial,hp.ne'⟩
  · rintro ⟨q,r,d⟩ h
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    simp only at he
    subst q
    rfl

def sift (u : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if u.Coprime n then f n else 0, by simp⟩

theorem sift_apply (u n : ℕ) (f : ArithmeticFunction ℂ) :
    sift u f n = if u.Coprime n then f n else 0 := rfl

theorem sift_mul (u : ℕ) (a b : ArithmeticFunction ℂ) :
    sift u (a*b) = sift u a * sift u b := by
  ext n
  rw [sift_apply,mul_apply,mul_apply,← sum_const_zero (s := n.divisorsAntidiagonal) (M := ℂ),
    ← Finset.sum_ite_irrel]
  refine sum_congr rfl fun p hp => ?_
  rw [sift_apply,sift_apply,← (Nat.mem_divisorsAntidiagonal.mp hp).1]
  simp only [Nat.coprime_mul_iff_right]
  split_ifs <;> grind

@[simp] theorem sift_one (u : ℕ) : sift u 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [sift_apply,one_apply,hn]

theorem sift_inv (u : ℕ) :
    sift u (moebius : ArithmeticFunction ℂ) * sift u (zeta : ArithmeticFunction ℂ) = 1 := by
  rw [← sift_mul,coe_moebius_mul_coe_zeta,sift_one]

theorem mu_norm (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem phi_eq (q : ℕ) :
    (q.totient : ℂ) =
      ∑ p ∈ q.divisorsAntidiagonal, (moebius p.1 : ℂ) * (p.2:ℂ) := by
  let φ : ArithmeticFunction ℂ := ⟨fun n => n.totient, by simp⟩
  let I : ArithmeticFunction ℂ := ⟨fun n => n, by simp⟩
  have he : (zeta : ArithmeticFunction ℂ) * φ = I := by
    ext n
    rw [coe_zeta_mul_apply]
    change (∑ d ∈ n.divisors, (d.totient:ℂ)) = n
    exact_mod_cast Nat.sum_totient n
  have hi : φ = (moebius : ArithmeticFunction ℂ) * I := by
    rw [← he,← mul_assoc,coe_moebius_mul_coe_zeta,one_mul]
  change φ q = _
  rw [hi,mul_apply]
  rfl

end TruthMines.Results.TwistDisks
