module

public import TruthMines.Results.ModularSwitch.Character

/-!
# Extracting one nontrivial character from a cyclic family
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {K : Type} [Field K] {q m N : ℕ} [NeZero q] {ξ ζ : K}

def coef (ξ : K) (g : ZMod q → K) (v : ZMod q) : K :=
  ∑ j, charVal ξ (v*j) * g j

theorem invert (h : IsPrimitiveRoot ξ q) (g : ZMod q → K) (z : ZMod q) :
    ∑ v : ZMod q, charVal ξ (v*(-z)) * coef ξ g v = (q:K)*g z := by
  simp only [coef, mul_sum, ← mul_assoc, ← char_add h, ← mul_add]
  rw [sum_comm]
  simp only [← sum_mul, char_orthogonal h, neg_add_eq_zero, ite_mul, zero_mul,
    Fintype.sum_ite_eq]

theorem exists_coef (h : IsPrimitiveRoot ξ q) (hq : (q:K) ≠ 0)
    {g : ZMod q → K} (hg : ∃ u v, g u ≠ g v) :
    ∃ v, v ≠ 0 ∧ coef ξ g v ≠ 0 := by
  by_contra! hn
  have hc (z : ZMod q) : (q:K)*g z = coef ξ g 0 := by
    rw [← invert h, sum_eq_single 0]
    · rw [zero_mul, char_zero, one_mul]
    · exact fun v _ hv => by rw [hn v hv, mul_zero]
    · simp
  obtain ⟨u,v,huv⟩ := hg
  exact huv (mul_left_cancel₀ hq ((hc u).trans (hc v).symm))

theorem char_pow (h : IsPrimitiveRoot ξ q) (u : ZMod q) (k : ℕ) :
    charVal ξ u ^ k = charVal ξ (u * (k : ZMod q)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, char_add h]

theorem char_period (h : IsPrimitiveRoot ξ q) (u : ZMod q) : charVal ξ u ^ q = 1 := by
  rw [char_pow h, ZMod.natCast_self, mul_zero, char_zero]

theorem coef_translate (h : IsPrimitiveRoot ξ q) (g : ZMod q → K)
    (v : ZMod q) (k : ℕ) :
    ∑ j, charVal ξ (v*j) * g ((k : ZMod q)+j) = charVal ξ (-v) ^ k * coef ξ g v := by
  rw [coef, mul_sum, char_pow h]
  apply Fintype.sum_equiv (Equiv.addLeft (k : ZMod q))
  intro j
  change _ = charVal ξ (-v*(k : ZMod q)) * (charVal ξ (v*((k : ZMod q)+j)) * g ((k : ZMod q)+j))
  rw [← mul_assoc, ← char_add h, neg_mul, mul_add, neg_add_cancel_left]

theorem extract (h : IsPrimitiveRoot ξ q) (hq : (q:K) ≠ 0)
    {g : ZMod q → K} (hg : ∃ u v, g u ≠ g v) {S : Finset (Freq N m)}
    (hs : ∀ j : ZMod q, InList (wave ζ) S (fun x : Point N => g ((x.card : ZMod q)+j))) :
    ∃ η : K, η^q = 1 ∧ η ≠ 1 ∧
      InList (wave ζ) S (fun x : Point N => η^x.card) := by
  obtain ⟨v, hv, ha⟩ := exists_coef h hq hg
  refine ⟨charVal ξ (-v), char_period h _, mt (char_one h _).mp (neg_ne_zero.mpr hv), ?_⟩
  have hf := InList.sum (s := univ) (fun j _ =>
    InList.scale (charVal ξ (v*j)) (hs j))
  have he (k : ℕ) : (coef ξ g v)⁻¹ * (charVal ξ (-v)^k * coef ξ g v) =
      charVal ξ (-v)^k := by
    rw [mul_left_comm, inv_mul_cancel₀ ha, mul_one]
  simpa only [coef_translate h g v, he] using InList.scale (coef ξ g v)⁻¹ hf


end TruthMines.Results.ModularSwitch
