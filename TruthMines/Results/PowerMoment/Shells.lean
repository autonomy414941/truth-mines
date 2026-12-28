module

public import TruthMines.Results.PowerMoment.Statement
public import TruthMines.Results.PowerMoment.Energy
public import TruthMines.Results.PowerMoment.Short

/-! # Counting by the shortest full-support relation among powers -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

lemma mem_triples {x : Triple} {B : ℕ} : x ∈ triples B ↔ Box B x := by
  simp [triples,Fintype.mem_piFinset,Box,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

lemma triples_card (B : ℕ) : #(triples B) = B^3 := by
  simp [triples,Fintype.card_piFinset,Nat.card_Icc,J]

def layer (ℓ X K j : ℕ) (s : Finset Triple) :=
  s.filter fun x => Long ℓ (X^j) x ∧ (j = K ∨ ¬ Long ℓ (X^(j+1)) x)

lemma layers_cover (ℓ : ℕ) (s : Finset Triple) (X K : ℕ) : ∀ x ∈ s,
    ∃ j ∈ range (K+1), x ∈ layer ℓ X K j s := by
  intro x hx
  let t := (range (K+1)).filter fun j => Long ℓ (X^j) x
  have ht : t.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,by simpa using Long.one ℓ x⟩⟩
  let j := t.max' ht
  obtain ⟨hj,hl⟩ := mem_filter.mp (t.max'_mem ht)
  refine ⟨j,hj,mem_filter.mpr ⟨hx,hl,or_iff_not_imp_left.mpr fun hne hlong => ?_⟩⟩
  have hu : j < K+1 := mem_range.mp hj
  have hs : j+1 ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega),hlong⟩
  exact Nat.not_succ_le_self j (t.le_max' _ hs)

variable {ℓ K j : ℕ}

lemma small_layers (hℓ : 3 ≤ ℓ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ j ≤ K, ∀ s : Finset Triple,
      (∀ x ∈ s, Box (X^K) x ∧ Primitive x) →
      #(layer ℓ X K j s) ≤ X^(K+2+2*(j+1)) := by
  obtain ⟨C,_,hc⟩ := short_bound hℓ (show 0 < (K:ℝ)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C)] with X hX hC j hj s hs
  have hp : 0 < X := hX
  rcases hj.eq_or_lt with rfl|hj
  · have hm : layer ℓ X j j s ⊆ triples (X^j) :=
      fun x hx => mem_triples.mpr (hs x (mem_filter.mp hx).1).1
    apply (card_le_card hm).trans
    rw [triples_card,← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  have he := hc (pow_pos hp (j+1)) (Nat.pow_le_pow_right hp hj) (layer ℓ X K j s)
    (fun x hx => ⟨(hs x (mem_filter.mp hx).1).1,(hs x (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2.2.resolve_left hj.ne⟩)
  have hh : ((X:ℝ)^K)^(1+(K:ℝ)⁻¹) = (X:ℝ)^(K+1) := by
    rw [← rpow_natCast_mul (by positivity),mul_add,mul_one,mul_inv_cancel₀ (by positivity),
      ← Nat.cast_one (R := ℝ),← Nat.cast_add,rpow_natCast]
  rw [Nat.cast_pow,Nat.cast_pow,hh] at he
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ ≤ (X:ℝ) * (X:ℝ)^(K+1) * ((X:ℝ)^(j+1))^2 :=
      he.trans (by gcongr)
    _ = _ := by rw [Nat.cast_pow,pow_add _ (K+2),pow_mul]; ring

end PowerMoment
