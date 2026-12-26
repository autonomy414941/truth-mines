module

public import TruthMines.Results.IntegerCapacity.Growth

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.Results.FractionLattices TruthMines.Core.Combinatorics
namespace TruthMines.Results.IntegerCapacity


variable {p q k : ℕ}

private theorem volume (hq : 0 < q) (hp : q ≤ p) (d : ℕ) :
    (strongPower (fractionGraph p q) d).indepNum * q ^ d ≤ p ^ d := by
  obtain ⟨S, hS, hcard⟩ := (strongPower (fractionGraph p q) d).exists_isNIndepSet_indepNum
  let f (z : S × (Fin d → Fin q)) (i : Fin d) : Fin p :=
    ⟨((z.1.val i).val + (z.2 i).val) % p, Nat.mod_lt _ (hq.trans_le hp)⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, u⟩ ⟨⟨y, hy⟩, v⟩ he
    have hc (i : Fin d) :
        (x i).val + (u i).val ≡ (y i).val + (v i).val [MOD p] :=
      congrArg Fin.val (congrFun he i)
    have hxy : x = y := by
      by_contra hn
      rw [isIndepSet_iff] at hS
      apply hS hx hy hn
      refine ⟨hn, ?_⟩
      intro i
      by_cases hi : x i = y i
      · exact Or.inl hi
      right
      obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp (hc i).symm
      refine ⟨hi, z, ?_⟩
      rw [← hz, Nat.cast_add, Nat.cast_add, abs_lt]
      omega
    subst y
    have huv : u = v := by
      funext i
      exact Fin.ext ((Nat.ModEq.add_left_cancel' _ (hc i)).eq_of_lt_of_lt
        ((u i).isLt.trans_le hp) ((v i).isLt.trans_le hp))
    subst v
    rfl
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard]
    using Fintype.card_le_of_injective f hf

private theorem grid (hq : 0 < q) (k : ℕ) :
    k ≤ (fractionGraph (k*q) q).indepNum := by
  let f (x : Fin k) : Fin (k*q) := ⟨x.val*q, Nat.mul_lt_mul_of_pos_right x.isLt hq⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq (congrArg Fin.val he))
  have hs : (fractionGraph (k*q) q).IsIndepSet (↑(univ.image f) : Set _) := by
    rw [isIndepSet_iff]
    intro x hx y hy hne h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨t, ht⟩ := h.2
    have h' : (i.val : ℤ) - j.val - k*t ≠ 0 := by
      intro he
      have heq : j.val ≡ i.val [MOD k] :=
        Nat.modEq_iff_dvd.mpr ⟨t, by linarith⟩
      exact hne (congrArg f (Fin.ext (heq.eq_of_lt_of_lt j.isLt i.isLt).symm))
    change |(↑(i.val*q : ℕ) : ℤ) - ↑(j.val*q : ℕ) - ↑(k*q : ℕ)*t| < (q : ℤ) at ht
    push_cast at ht
    rw [show (i.val : ℤ)*q - j.val*q - k*q*t =
        ((i.val : ℤ) - j.val - k*t)*q by ring, abs_mul,
      abs_of_nonneg (Int.natCast_nonneg q)] at ht
    exact ht.not_ge (le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.one_le_abs h'))
  simpa only [card_image_of_injective _ hf, card_univ, Fintype.card_fin] using hs.card_le_indepNum

private theorem integer_bound (hk : 2 ≤ k) (hq : 0 < q) :
    shannonCapacity (fractionGraph (k*q) q) ≤ (k : ℝ) := by
  apply ciSup_le
  rintro ⟨d,hd⟩
  have hv := volume hq (show q ≤ k*q from Nat.le_mul_of_pos_left _ (by omega)) d
  rw [mul_pow] at hv
  have hl := Nat.le_of_mul_le_mul_right hv (pow_pos hq d)
  have he : ((strongPower (fractionGraph (k*q) q) d).indepNum : ℝ) ≤ (k : ℝ)^d := by
    exact_mod_cast hl
  change _ ^ ((1 : ℝ) / d) ≤ _
  rw [one_div]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd.ne')

/-- A fraction graph of parameter at least two benefits from coding
across uses exactly when the parameter is nonintegral. -/
theorem strict_iff_proof (hq : 0 < q) (hp : 2*q ≤ p) :
    ((fractionGraph p q).indepNum : ℝ) < shannonCapacity (fractionGraph p q) ↔ ¬ q ∣ p := by
  have hk : 2 ≤ p / q := (Nat.le_div_iff_mul_le hq).mpr hp
  constructor
  · intro h hd
    have he := Nat.div_mul_cancel hd
    have hl := grid hq (p/q)
    have hu := integer_bound hk hq
    rw [he] at hl hu
    exact h.not_ge (hu.trans (by exact_mod_cast hl))
  · intro hd
    have hv := volume hq (show q ≤ p by omega) 1
    rw [indepNum_eq_of_iso (strongPowerOneIso _), pow_one, pow_one] at hv
    have hb := (Nat.le_div_iff_mul_le hq).mpr hv
    have hh := lt_of_le_of_ne (Nat.div_mul_le_self p q) (fun he =>
      hd ⟨p/q, by rw [mul_comm]; exact he.symm⟩)
    exact lt_of_le_of_lt (by exact_mod_cast hb) (strict_growth_proof hk hq hh)

end TruthMines.Results.IntegerCapacity
