module

public import TruthMines.MahlerPeriods.Growth
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rational germs and exceptional subspaces

Linear independence of the rational germs rules out every fixed proper
rational subspace, even after clearing arbitrary common denominators.
Consequently the Archimedean subspace theorem gives a product
lower bound on a set belonging to the ultrafilter.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter Core.NumberTheory.Transcendence

variable [Sampling]

variable {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ}

theorem avoids (hx : LinearIndependent ℚ (germ ∘ x)) (W : Submodule ℚ (ι → ℚ))
    (hW : W ≠ ⊤) : ∀ᶠ n in along, (fun i => x i n) ∉ W := by
  classical
  apply (Ultrafilter.eventually_not (f := Sampling.filter)).mpr
  intro h
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let e := Pi.basisFun ℚ ι
  have he (v : ι → ℚ) : ∑ i, f (e i) * v i = f v := by
    conv_rhs => rw [← e.sum_repr v, map_sum]
    simp only [map_smul, e, Pi.basisFun_repr, smul_eq_mul, mul_comm]
  have hz : germ (∑ i, f (e i) • x i) = 0 := by
    apply germ_eq_zero.mpr
    filter_upwards [h] with n hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (he (fun i => x i n)).trans (LinearMap.mem_ker.mp (hker hn))
  simp only [map_sum, germ_smul] at hz
  have hzero := Fintype.linearIndependent_iff.mp hx (fun i => f (e i)) hz
  apply hf
  apply LinearMap.ext
  intro v
  rw [← he]
  simp [hzero]

variable {p : ℕ → ι → ℤ} {d : ℕ → ℤ}

theorem avoids_integer (hx : LinearIndependent ℚ (germ ∘ x))
    (hp : ∀ᶠ n in along, d n ≠ 0 ∧ ∀ i, (p n i : ℚ) = d n * x i n)
    (W : Submodule ℚ (ι → ℚ)) (hW : W ≠ ⊤) :
    ∀ᶠ n in along, (fun i => (p n i : ℚ)) ∉ W := by
  filter_upwards [avoids hx W hW, hp] with n hn hnp
  intro h
  apply hn
  have hd : (d n : ℚ) ≠ 0 := by exact_mod_cast hnp.1
  have he : (d n : ℚ)⁻¹ • (fun i => (p n i : ℚ)) = fun i => x i n := by
    ext i
    simp [hnp.2, hd]
  rw [← he]
  exact W.smul_mem _ h

/-- The product lower bound needed at the sampling filter. The
coefficient field can be given with any choice of base field. -/
@[expose] def ProductBound (L : Type) [Field L] [Algebra L ℂ] : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ} {p : ℕ → ι → ℤ} {d : ℕ → ℤ},
    2 ≤ Fintype.card ι → LinearIndependent ℚ (germ ∘ x) →
    (∀ᶠ n in along, d n ≠ 0 ∧ ∀ i, (p n i : ℚ) = d n * x i n) →
    ∀ A : Matrix ι ι ℂ, LinearIndependent ℂ A.row →
    (∀ i j, A i j ∈ Set.range (algebraMap L ℂ)) →
    ∀ᶠ n in along, 1 < (∏ i, ‖A.mulVec (fun j => (p n j : ℂ)) i‖) * ‖p n‖

theorem productBound_of_integer {L : Type} [Field L] [Algebra L ℂ]
    {E : IntermediateField ℚ ℂ} {P : (∅ : Finset Nat.Primes) → Type}
    [∀ p, NormedField (P p)] [∀ p, CharZero (P p)] {D : ∀ p, IntermediateField ℚ (P p)}
    (hsub : CurvePeriods.IntegerProduct ∅ E D) (hL : ∀ z : L, algebraMap L ℂ z ∈ E) :
    ProductBound L := by
  intro ι _ x p d hdim hx hp A ha hA
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hS, h⟩ := hsub ι hdim A (fun _ => 0) ha (fun i => isEmptyElim i)
    (fun i j => by obtain ⟨z, he⟩ := hA i j; rw [← he]; exact hL z)
    (fun i => isEmptyElim i) 1 zero_lt_one
  have hout : ∀ᶠ n in along, ∀ W : S, (fun j => (p n j : ℚ)) ∉ W.val :=
    eventually_all.mpr fun W => avoids_integer hx hp W.val (hS _ W.property)
  filter_upwards [hout, avoids_integer hx hp ⊥ bot_ne_top] with n hn hne
  have hnz : p n ≠ 0 := fun he => hne (by simp [he]; rfl)
  by_contra! hsmall
  have hb : (∏ i, ‖A.mulVec (fun j => (p n j : ℂ)) i‖) ≤ ‖p n‖⁻¹ :=
    by simpa only [one_div] using (le_div_iff₀ (norm_pos_iff.mpr hnz)).mpr hsmall
  obtain ⟨W, hW, hw⟩ := h (p n) hnz (by simpa [Real.rpow_neg_one] using hb)
  exact hn ⟨W, hW⟩ hw

end TruthMines.MahlerPeriods
