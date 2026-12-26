module

public import TruthMines.Results.UndirectedCirculants.Statement
public import TruthMines.Results.CirculantBases.Circulants
public import TruthMines.Results.FixedOrderBases.Limit
public import TruthMines.Results.FixedOrderBases.Quiet


/-! # The finite optimization problem and its counting bound -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {h t w : ℕ}

theorem count [NeZero w] {a : Fin t → ZMod w} (ha : Restricted h 2 w a) :
    h.factorial * w ≤ (2*t) ^ h := by
  let g (p : Fin 2 × Fin t) := (sign p.1 : ZMod w) * a p.2
  let f (s : Finset (Fin 2 × Fin t)) := ∑ x ∈ s, g x
  let S := (univ : Finset (Fin 2 × Fin t)).powersetCard h
  have he : S.image f = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨e, s, hx⟩ := ha x
    let y (i : Fin h) := (s i, e i)
    have hy : Function.Injective y := fun _ _ he => e.injective (congrArg Prod.snd he)
    refine mem_image.mpr ⟨univ.image y, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_image_of_injective _ hy, card_univ, Fintype.card_fin]
    · unfold f
      rwa [sum_image hy.injOn]
  have hc : w ≤ (2*t).choose h := by
    have := card_image_le (s := S) (f := f)
    rw [he, card_univ, ZMod.card] at this
    simpa [S] using this
  have hh := Nat.mul_le_mul_left h.factorial hc
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact hh.trans (Nat.descFactorial_le_pow _ _)

lemma rates_bound : (1 / (h.factorial : ℝ)) ∈ upperBounds (rates h) := by
  rintro x ⟨t, w, ht, hw, ⟨a, ha⟩, rfl⟩
  have : NeZero w := ⟨hw.ne'⟩
  have hf : 0 < (h.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hf, one_mul, mul_comm]
  exact_mod_cast count ha

theorem rate_le {x : ℝ} (hx : x ∈ rates h) : x ≤ coefficient h :=
  le_csSup ⟨_, rates_bound⟩ hx

theorem bounds (hh : 0 < h) : 0 < coefficient h ∧ coefficient h ≤ 1 / (h.factorial : ℝ) := by
  have ha : Restricted h 2 1 (fun _ : Fin h => 0) :=
    fun _ => ⟨Function.Embedding.refl _, fun _ => 0, Subsingleton.elim _ _⟩
  have hx : 1 / (2 * h : ℝ) ^ h ∈ rates h :=
    ⟨h, 1, hh, one_pos, ⟨_, ha⟩, by rw [Nat.cast_one]⟩
  exact ⟨lt_of_lt_of_le (by positivity) (rate_le hx), csSup_le ⟨_, hx⟩ rates_bound⟩

end TruthMines.Results.UndirectedCirculants
