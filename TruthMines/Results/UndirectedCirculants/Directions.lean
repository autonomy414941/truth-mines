module

import Mathlib.Data.ZMod.QuotientRing
public import TruthMines.Results.UndirectedCirculants.Offsets


/-! # Simultaneous short directions for every signed support -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

open Matrix

def Spread (h t M W : ℕ) : Prop :=
  ∃ v : Fin t → Fin W → ZMod M, ∀ (f : Fin h ↪ Fin t) (s : Fin h → Fin 2) (y : ZMod M),
    ∃ x : Fin h → Fin W, ∑ i, (sign (s i) : ZMod M) * v (f i) (x i) = y

variable {k t D P W : ℕ}

lemma sign_sq (s : Fin 2) : sign s * sign s = 1 := by unfold sign; split <;> simp

private theorem realize (d : Fin t → Option (Fin k) → ℤ)
    (m : Option (Fin k) → ℕ) (hm : ∀ i, 0 < m i) (hc : Pairwise fun i j => (m i).Coprime (m j))
    (h : ∀ (f : Option (Fin k) ↪ Fin t) (y : Option (Fin k) → ℤ), ∃ x : Option (Fin k) → ℤ,
      (∀ i, 2 * |x i| < W) ∧ ∀ j, (m j : ℤ) ∣ (columns d f *ᵥ x) j - y j) :
    Spread (k+1) t (∏ i, m i) W := by
  let e := (ZMod.prodEquivPi m hc).symm.toAddEquiv
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  let a : Option (Fin k) ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by simp)
  let v (i : Fin t) (u : Fin W) : (j : Option (Fin k)) → ZMod (m j) :=
    fun j => ((d i j * signed u : ℤ) : ZMod (m j))
  refine ⟨fun i u => e (v i u), fun f s y => ?_⟩
  let g := a.toEmbedding.trans f
  obtain ⟨x, hx, hy⟩ := h g (fun j => (e.symm y j).val)
  have pick (i : Option (Fin k)) : ∃ u : Fin W, sign (s (a i)) * signed u = x i := by
    have hu : 2 * |sign (s (a i)) * x i| < W := by
      unfold sign
      split <;> simpa using hx i
    obtain ⟨u, h⟩ := signed_range hu
    exact ⟨u, by rw [h, ← mul_assoc, sign_sq, one_mul]⟩
  choose z hz using pick
  refine ⟨z ∘ a.symm, ?_⟩
  rw [← Equiv.sum_comp a]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, ← zsmul_eq_mul, ← map_zsmul, ← map_sum]
  apply e.symm.injective
  rw [AddEquiv.symm_apply_apply]
  ext j
  rw [Finset.sum_apply]
  have hsum : (∑ i, sign (s (a i)) • v (f (a i)) (z i) j) =
      ((columns d g *ᵥ x) j : ZMod (m j)) := by
    simp only [mulVec, dotProduct, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    change sign (s (a i)) • ((d (f (a i)) j * signed (z i) : ℤ) : ZMod (m j)) =
      ((d (f (a i)) j * x i : ℤ) : ZMod (m j))
    rw [zsmul_eq_mul, ← Int.cast_mul, mul_left_comm, hz]
  simp only [Pi.smul_apply, hsum]
  symm
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hy j)

/-- For every sufficiently large scale X the cost per label is X + O(1).
The cyclic group has order at least X^h and is divisible by L. -/
theorem spread_exists (k t L : ℕ) (hL : 0 < L) :
    ∃ B : ℕ, ∀ X : ℕ, B < X → ∃ M : ℕ, L ∣ M ∧ X ^ (k+1) ≤ M ∧
      M ≤ (X+B) ^ (k+1) ∧ Spread (k+1) t M (X+B) := by
  let w : Fin k ↪ (Fin k ⊕ Fin t) := Function.Embedding.inl
  obtain ⟨d', ha, _⟩ := quiet_directions w
  let d := front d' ∘ (Function.Embedding.inr : Fin t ↪ Fin k ⊕ Fin t)
  have hd : Balanced d := ha.front.toBalanced.comp _
  let det (f : Option (Fin k) ↪ Fin t) := (columns d f).det.natAbs
  let D := L * k.factorial * ∏ f, det f
  have hp : 0 < D := Nat.mul_pos (Nat.mul_pos hL (Nat.factorial_pos _))
    (prod_pos fun f _ => Int.natAbs_pos.mpr (hd.full.det f))
  have hdD (f : Option (Fin k) ↪ Fin t) : (columns d f).det ∣ (D : ℤ) := by
    have hh : det f ∣ D := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ f)) _
    exact Int.natAbs_dvd_natAbs.mp hh
  choose b hb using fun f => signed_box _ (hdD f) (hd.first f)
  obtain ⟨c, hc⟩ := scales hp (show k.factorial ∣ D from
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  let B := c + (univ.sup b + 1)
  refine ⟨B, fun X hX => ?_⟩
  obtain ⟨P, hx, hP, hm, hcop⟩ := hc X
  let m (j : Option (Fin k)) := P + delta D j
  have hpos (j) : 0 < m j := by unfold m; omega
  have hlo (j) : X ≤ m j := by unfold m; omega
  have hhi (j) : m j ≤ X+B := (hm j).trans (by unfold B; omega)
  refine ⟨∏ i, m i, ?_, ?_, ?_, realize d m hpos hcop ?_⟩
  · have hl : L ∣ D := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    apply dvd_trans (hl.trans hP)
    simp [m, delta]
  · simpa only [prod_const, card_univ, Fintype.card_option, Fintype.card_fin] using
      prod_le_prod (s := univ) (f := fun _ => X) (g := m) (fun j _ => hlo j)
  · simpa only [prod_const, card_univ, Fintype.card_option, Fintype.card_fin] using
      prod_le_prod (s := univ) (f := m) (g := fun _ => X+B) (fun j _ => hhi j)
  · intro f y
    have hf := le_sup (f := b) (mem_univ f)
    have hpc : P ≤ X + c := by simpa [delta] using hm none
    unfold B at hX ⊢
    obtain ⟨x, h, hh⟩ := hb f P hP (by omega) y
    exact ⟨x, fun i => by have := h i; omega, hh⟩

end TruthMines.Results.UndirectedCirculants
