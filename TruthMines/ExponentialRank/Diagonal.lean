import TruthMines.ExponentialRank.Uniform

/-! The diagonal gives exponential growth over the binary field, even
if the analytic rank is rounded up to an integer. -/

namespace TruthMines.ExponentialRank
open SharpBias AlgebraicIndependent Finset
open scoped Classical
noncomputable section

def diagonal (F S : Type) [Field F] [Fintype S] (r : ℕ) (o : Fin r) (j : S → Fin r) : F :=
  if j = (fun _ => o) then 1 else 0

variable (F S : Type) [Field F] [Fintype S] [DecidableEq S] (r : ℕ)

theorem diagonal_rank [Nonempty S] :
    GeomAtLeast (I := fun _ : S => Fin r) (diagonal F S r) r := by
  intro E _ _ x hx
  have hz : ∀ o, ∃ i : S, x ⟨i,o⟩ = 0 := by
    intro o
    have hh := hx o
    simpa [value, extend, slots, diagonal, apply_ite (algebraMap F E), ite_mul,
      prod_eq_zero_iff] using hh
  choose i hi using hz
  let z : (Σ o, {j : S // j ≠ i o}) → E := fun t => x ⟨t.2.val,t.1⟩
  have hs : Set.range x ⊆ (matroid F E).closure (Set.range z) := by
    rintro a ⟨⟨j,o⟩, rfl⟩
    by_cases h : j = i o
    · rw [h, hi, matroid_closure_eq]
      exact zero_mem _
    · apply (matroid F E).subset_closure
      exact ⟨⟨o,⟨j,h⟩⟩,rfl⟩
  have hu := (matroid F E).eRk_mono hs
  rw [Matroid.eRk_closure_eq] at hu
  have hb := hu.trans (((matroid F E).eRk_le_encard _).trans (range_size z))
  apply (add_le_add_left hb (r : ℕ∞)).trans
  norm_cast
  have hc : ∀ o, Fintype.card {j : S // j ≠ i o} = Fintype.card S - 1 :=
    fun o => by rw [Fintype.card_subtype_compl (· = i o), Fintype.card_subtype_eq]
  simp only [Fintype.card_sigma, hc, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel Fintype.card_pos, mul_comm]
  exact le_rfl

private theorem complementary {X : Type} [Fintype X] [Nonempty X] (p : X → Prop) :
    chance (fun x => ¬p x) = 1 - chance p := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [chance_eq, chance_eq, Fintype.card_subtype_compl, Nat.cast_sub
    (Fintype.card_le_of_injective _ Subtype.val_injective), sub_div, div_self hp]

theorem diagonal_bias [Fintype F] :
    bias (I := fun _ : S => Fin r) (diagonal F S r) =
      (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ Fintype.card S)^r := by
  let e := Equiv.piComm (fun (_ : S) (_ : Fin r) => F)
  have he : (fun x : S → Fin r → F => ∀ o, contract (I := fun _ : S => Fin r)
      (diagonal F S r) x o = 0) = (fun x : Fin r → S → F => ∀ o, ¬∀ i, x o i ≠ 0) ∘ e := by
    funext x
    simp [e, Function.comp, Function.swap, contract, diagonal, ite_mul, prod_eq_zero_iff]
  have hc : chance (fun a : F => a = 0) = 1 / Fintype.card F := by
    rw [chance_eq, Fintype.card_subtype_eq, Nat.cast_one]
  have hchance : bias (I := fun _ : S => Fin r) (diagonal F S r) =
      chance (fun x : Fin r → S → F => ∀ o, ¬∀ i, x o i ≠ 0) := by
    rw [bias, he]
    convert chance_equiv e (fun x : Fin r → S → F => ∀ o, ¬∀ i, x o i ≠ 0) using 2
  rw [hchance, chance_product (Fin r) (fun x : S → F => ¬∀ i, x i ≠ 0),
    Fintype.card_fin, complementary, chance_product S (fun a : F => a ≠ 0),
    complementary (fun a : F => a = 0), hc]

theorem exponential_example (k : ℕ) :
    ∃ T : Fin (2^k) → (Fin (k+1) → Fin (2^k)) → ZMod 2,
      GeomAtLeast (I := fun _ : Fin (k+1) => Fin (2^k)) T (2^k) ∧
      analyticRank (I := fun _ : Fin (k+1) => Fin (2^k)) T ≤ 1 := by
  refine ⟨_,diagonal_rank _ _ _,?_⟩
  rw [analyticRank, diagonal_bias, ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
  have hb : (0 : ℝ) ≤ (1 - 1/2)^(k+1) := by positivity
  have hb' : (1 - 1/2 : ℝ)^(k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh := one_add_mul_le_pow (a := -((1 - 1/2 : ℝ)^(k+1))) (by linarith) (2^k)
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, Nat.cast_pow, Nat.cast_ofNat] at hh
  have he : (2 : ℝ)^k * (1 - 1/2)^(k+1) = 1/2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hl := Real.log_le_log (x := (2 : ℝ)⁻¹) (by norm_num)
    (show (2 : ℝ)⁻¹ ≤ (1 - (1 - 1/2)^(k+1))^(2^k) by linarith)
  rw [Real.log_inv] at hl
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
  linarith

end
end TruthMines.ExponentialRank
