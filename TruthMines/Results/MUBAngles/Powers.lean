module

public import TruthMines.Results.MUBAngles.Quadratic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [IsAlgClosed K]

/-- Action on *every* root of a given order, including roots of smaller exact order. -/
def ActsBy (N a : ℕ) (σ : K ≃ₐ[ℚ] K) : Prop :=
  ∀ z : K, z^N = 1 → σ z = z^a

omit [IsGalois ℚ K] [IsAlgClosed K] in
private theorem on_generator {N a : ℕ} [NeZero N] {z : K}
    (hz : IsPrimitiveRoot z N) (σ : K ≃ₐ[ℚ] K) (hσ : σ z = z^a) : ActsBy N a σ := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one ht
  rw [map_pow, hσ, ← pow_mul, mul_comm, pow_mul]

/-- Every reduced residue gives a twist of the whole configuration. -/
theorem power_lift {N a : ℕ} [NeZero N] (ha : a.Coprime N) :
    ∃ σ : K ≃ₐ[ℚ] K, ActsBy N a σ := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have hc : IsConjRoot ℚ (z^a) z := by
    have hir := Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)
    exact ((hz.pow_of_coprime _ ha).minpoly_eq_cyclotomic_of_irreducible hir).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible hir)
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  exact ⟨σ, on_generator hz σ hσ⟩

omit [IsGalois ℚ K] [IsAlgClosed K] in
private theorem fixes_mod {n N a : ℕ} {σ : K ≃ₐ[ℚ] K} (ha : ActsBy N a σ)
    (hn : 1 < n) (hd : n ∣ N) {z : K} (hz : IsPrimitiveRoot z n) (hf : σ z = z) :
    a ≡ 1 [MOD n] := by
  have he := (ha z ((hz.pow_eq_one_iff_dvd _).mpr hd)).symm.trans hf
  unfold Nat.ModEq
  apply hz.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [Nat.mod_eq_of_lt hn, pow_one, hz.eq_orderOf, pow_mod_orderOf, he]

/-- Simultaneous sign reversal on a square root and trivial action at 24. -/
theorem reversing_power {N d : ℕ} [NeZero N] (hN : 24 ∣ N)
    (hd : OutsideSmallClasses d) {q : K} (hq : q^2 = d) :
    ∃ (ρ : K ≃ₐ[ℚ] K) (a : ℕ), a.Coprime N ∧ ActsBy N a ρ ∧ a ≡ 1 [MOD 24] ∧ ρ q = -q := by
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 8
  obtain ⟨v, hv⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have hu4 : u ^ 4 = -1 :=
    (hu.pow (by decide) (by decide : 8 = 4*2)).eq_neg_one_of_two_right
  have hv3 := hv.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hv3
  have hi : (u^2)^2 = -1 := by rw [← pow_mul]; exact hu4
  have hs : (u-u^3)^2 = 2 := by linear_combination (u^2-2) * hu4
  have ht : (2*v+1)^2 = -3 := by linear_combination 4 * hv3
  obtain ⟨ρ, hi', hs', ht', he⟩ := move_sqrt hd hq hi hs ht
  have hu' : ρ u = u := by
    have h : (u-u^3)*(1+u^2) = 2*u := by linear_combination -u * hu4
    have h' := congrArg ρ h
    rw [map_mul, hs', map_add, map_one, hi', map_mul, map_ofNat] at h'
    linear_combination (h - h') / 2
  have hv' : ρ v = v := by
    rw [map_add, map_one, map_mul, map_ofNat] at ht'
    linear_combination ht' / 2
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  obtain ⟨a, -, ha, he'⟩ := hz.isPrimitiveRoot_iff.mp
    (hz.map_of_injective (f := ρ) ρ.injective)
  have hρ := on_generator hz ρ he'.symm
  refine ⟨ρ, a, ha, hρ, ?_, he⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp
    ⟨fixes_mod hρ (by decide) (dvd_trans (by decide : 8 ∣ 24) hN) hu hu',
      fixes_mod hρ (by decide) (dvd_trans (by decide : 3 ∣ 24) hN) hv hv'⟩

end TruthMines.Results.MUBAngles
