module

public import TruthMines.Results.CrossPolytopePacking.Packing
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume covered by an arbitrary translative packing

The estimate holds for every translated cube of side length at least
70000 in every sufficiently large dimension, including for infinite
packings. Only centers in the cube enlarged by one on each face can
contribute. The finite box bound proves that these form a finite set.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {n : ℕ}

private lemma translated_ball_volume (hn : 0 < n) (p : Fin n → ℝ) :
    volume {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1} =
      ENNReal.ofReal (2^n / n.factorial) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B := {x : Fin n → ℝ | ∑ i, |x i| ≤ 1}
  have e : {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1} =
      (fun x => x + -p) ⁻¹' B := by
    ext x
    simp [B, sub_eq_add_neg]
  rw [e, measure_preimage_add_right]
  have hΓ : Gamma (1 + 1) = 1 := by simpa using Gamma_nat_eq_factorial 1
  simpa only [B, Real.rpow_one, one_div, inv_one, ENNReal.ofReal_one, one_pow, one_mul,
    hΓ, mul_one, Fintype.card_fin, div_one, Gamma_nat_eq_factorial] using
    volume_sum_rpow_le (Fin n) (le_refl (1 : ℝ)) 1

private lemma finite_of_bound {α : Type} {S : Set α} {x y : ℝ} (hx : 0 < x)
    (h : ∀ F : Finset α, (F : Set α) ⊆ S → (#F : ℝ) * x ≤ y) : S.Finite := by
  by_contra hi
  obtain ⟨m, hm⟩ := exists_nat_gt (y / x)
  obtain ⟨F, hF, he⟩ := Set.Infinite.exists_subset_card_eq hi m
  rw [← he] at hm
  exact ((div_lt_iff₀ hx).mp hm).not_ge (h F hF)

/-- Uniform upper bound on the fraction covered by any packing of
translates of the unit ℓ¹ ball, in every sufficiently large cube. -/
theorem cross_polytope_density_proof :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : ℝ, 70000 ≤ L →
      ∀ o : Fin n → ℝ, ∀ C : Set (Fin n → ℝ),
      (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) →
      let Q := Set.Icc o (fun i => o i + L)
      volume (Q ∩ ⋃ p ∈ C, {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1}) ≤
        ENNReal.ofReal (0.696^n) * volume Q := by
  obtain ⟨M, D, hM, _, h⟩ := cross_polytope_packing_proof
  refine ⟨max M ⌈D⌉₊, ?_⟩
  intro n hn L hL o C hd Q
  have hn' := hM.trans_le (le_max_left _ _ |>.trans hn)
  have hD : D ≤ (n : ℝ) :=
    (Nat.le_ceil D).trans (Nat.cast_le.mpr ((le_max_right ..).trans hn))
  have hL' : 0 ≤ L := by linarith
  let S := {p ∈ C | ∀ i, o i - 1 ≤ p i ∧ p i ≤ o i + L + 1}
  have hb (F : Finset (Fin n → ℝ)) (hF : (F : Set _) ⊆ S) :
      (#F : ℝ) * (2^n / n.factorial) ≤ (0.696*L)^n := by
    let shift := fun p : Fin n → ℝ => p - (fun i => o i - 1)
    have hi : Function.Injective shift := fun _ _ e => sub_left_inj.mp e
    rw [← card_image_of_injective F hi]
    refine le_trans (h n ((le_max_left ..).trans hn) (L+2)
      (hD.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
      (F.image shift) ?_ ?_) (pow_le_pow_left₀ (by positivity) (by linarith) n)
    · intro p hp i
      obtain ⟨p, hp₀, rfl⟩ := mem_image.mp hp
      change 0 ≤ p i - (o i - 1) ∧ p i - (o i - 1) ≤ L + 2
      obtain ⟨h₁, h₂⟩ := (hF hp₀).2 i
      constructor <;> linarith
    · intro p hp q hq hne
      obtain ⟨p, hp₀, rfl⟩ := mem_image.mp hp
      obtain ⟨q, hq₀, rfl⟩ := mem_image.mp hq
      simpa only [shift, Pi.sub_apply, sub_sub_sub_cancel_right] using
        hd p (hF hp₀).1 q (hF hq₀).1 (fun e => hne (congrArg shift e))
  have fin : S.Finite := finite_of_bound (by positivity) hb
  have hc := hb fin.toFinset (by simp)
  have hsub : (Q ∩ ⋃ p ∈ C, {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1}) ⊆
      ⋃ p ∈ fin.toFinset, {x : Fin n → ℝ | ∑ i, |x i - p i| ≤ 1} := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨p, hp, hd'⟩ := Set.mem_iUnion₂.mp hx'
    refine Set.mem_iUnion₂.mpr ⟨p, fin.mem_toFinset.mpr ⟨hp, ?_⟩, hd'⟩
    intro i
    have hi : |x i - p i| ≤ 1 :=
      (single_le_sum (f := fun j => |x j - p j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hd'
    have h₁ : o i ≤ x i := hx.1 i
    have h₂ : x i ≤ o i + L := hx.2 i
    rw [abs_le] at hi
    constructor <;> linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [translated_ball_volume hn', sum_const, nsmul_eq_mul, Q, Real.volume_Icc_pi,
    add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin]
  have he := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL'] at he
  exact he

end TruthMines.Results.CrossPolytopePacking
