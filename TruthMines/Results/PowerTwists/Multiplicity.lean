module

public import TruthMines.Results.PowerTwists.Saving
public import TruthMines.Results.RationalTwists.Multiplicity

/-!
# Uniformly bounded multiplicity of a superelliptic twist

Apply the joint radical estimate to the k cover values. The shared
label enters the radical only once. The saving forces every such
tuple at large height onto a fixed proper algebraic locus.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

open TruthMines.Core.NumberTheory Vojta.Unbounded Vojta.Unbounded.LinearForms

variable {F : ℤ[X]} (f : Pullback F) {m : ℕ}

include f in
theorem multiplicity (hm : 0 < m) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ M : ℝ, 0 < M ∧ ∀ d : ℕ, Free m d → Bound (represents F m d) M := by
  obtain ⟨k,hk,η,hη,h⟩ := saving f hm hF hg
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨P,hP,h'⟩ := jointRadicalBound (Fin k) η hη
  obtain ⟨C,hC⟩ := h' 1 zero_lt_one
  obtain ⟨L,hL⟩ := h (C * cost 1 ℚ)
  let R (d : ℕ) (p : Point) := Free m d ∧ represents F m d p
  suffices hh : ∃ M : ℝ, 0 < M ∧ ∀ d, Bound (R d) M by
    obtain ⟨M,hM,hu⟩ := hh
    exact ⟨M,hM,fun d hd => (hu d).mono fun _ hp => ⟨hd,hp⟩⟩
  apply uniform_fibres f R (fun _ _ hp => hp.2.1) hP (L := L)
  intro d u hu
  by_contra hz
  have hd := Nat.pos_of_ne_zero (TruthMines.Core.NumberTheory.PowerFree.free_ne_zero (hu ⟨0,hk⟩).2.2.1)
  have he (i : Fin k) := coverValue_good f (hu i).1
  have hj := hC ℚ (coverValue f ∘ u) hz (fun i => (he i).1) (fun i => (he i).2)
  choose a ha hs hl using fun i => hL d (u i) (hu i).2.2.1 (hu i).2.2.2
    (hu i).1 (hu i).2.1
  have hp := prod_pos (s := univ) (fun i _ => ha i)
  have hb := joint_cost f u (Nat.mul_pos hd hp) (fun i => ⟨(hu i).1,
    (hs i).enlarge (k := 1) (Nat.mul_pos hd hp)
      (by rw [pow_one]; exact mul_dvd_mul_left d (dvd_prod_of_mem a (mem_univ i)))⟩)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_prod,
    log_prod (fun i _ => by exact_mod_cast (ha i).ne')] at hb
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hl i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),← mul_sum] at hh
  simp only [Function.comp_apply] at hj hb
  linarith only [hh,hj,hb]

end PowerTwists
