module

public import TruthMines.Results.CompressionRate.Growth
public import TruthMines.Results.CompressionRate.Rounding

/-!
# A deterministic covering table for the large-domain case

All observations with many large domains will be covered by special
messages. The table meets the cost constraint for each such observation,
including those for which the designated positions are different.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open Filter

noncomputable section

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {n : ℕ}
    {F : Finset (Finset X)} {δ a b C K c η : ℝ}

private theorem cap_zero_start (X : Type*) [Fintype X] (C : ℝ) (hn : 0 < (n : ℝ)) :
    2 * (C / n) * (max (0 : ℝ) 0 + n * Fintype.card X) ≤ 2 * C * Fintype.card X := by
  rw [max_self, zero_add]
  apply le_of_eq
  field_simp

private theorem capped_lower (h : Margin F a c) (ha : 0 ≤ a) (hc : 0 < c)
    (hb : 0 < b) (hC : 0 ≤ C) (hscale : Fintype.card X ≤ C * b^2) (hk : 0 ≤ K)
    (hη : η = δ * c / 2) (hη' : 0 < η) (hn : 0 < (n : ℝ))
    (hcharge : exp (c - K) * Fintype.card (Finset X) ≤
      (1 - exp (-η)) * exp (-(2 * C * Fintype.card X) * Fintype.card X))
    (hnet : 2 * (n * width F) + 4 ≤
      exp (n * η - (C * (Fintype.card X + a)^2 + (Fintype.card (Finset X) + 1 : ℝ) * K)))
    (s : Z → Fin n → Obs F) (p : Z → Fin n → Option (Finset X))
    (hs : ∀ z, n * δ ≤ (large (s z)).card)
    (hp : ∀ z i, ∃ T ⊆ (s z i).1, Allowed (p z i) T)
    (hcount : ∀ z, (forced (p z)).card ≤ Fintype.card (Finset X) + 1)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D : Word X n → Word X n,
      (2 * (n * width F) + 3) * (∑ z, w z) ≤
        ∑ u, ∑ z, if Capped (s z) (p z) (n * (a + b)) u (D u) then w z else 0 := by
  obtain ⟨D, hd⟩ := h.paths_bound ha hc.le hη' (div_nonneg hC hn.le) hcharge
    (cap_zero_start X C hn) s p hp w hw
  have he := hd.trans (drop_tail hn hb.le hC hscale s p w hw D)
  rw [show potential (C / n) 0 = 1 by simp [potential], mul_one] at he
  have htotal : (2 * (n * width F) + 4) * ∑ z, w z ≤
      ∑ z, w z * exp (∑ i, (charge c η K (s z i) (p z i) -
        C / n * (Fintype.card X + a)^2)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [mul_comm _ (w z)]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    exact hnet.trans (exp_le_exp.2
      (net_gain (a := a) (C := C) (s z) (p z) hn hc.le hk hη (hs z) (hcount z)))
  exact ⟨D, by linarith [htotal.trans he]⟩

/-- Inputs with at least a fraction δ of large domains. -/
abbrev Many (F : Finset (Finset X)) (n : ℕ) (δ : ℝ) :=
  {s : Fin n → Obs F // n * δ ≤ (large s).card}

/-- For all sufficiently long words, a single decoder covers all the
inputs in this case, using only special messages. -/
theorem Margin.cover_many (h : Margin F a c) (ha : 0 ≤ a) (hc : 0 < c)
    (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Word X n → Word X n, ∀ s : Fin n → Obs F,
      n * δ ≤ (large s).card → ∃ u, Special F u ∧ (cost u : ℝ) ≤ n * (a + b) ∧
        ∀ i, Hit (s i) (u i) (D u i) := by
  classical
  let η := δ * c / 2
  have hη : 0 < η := by unfold η; positivity
  let C := (Fintype.card X : ℝ) / b^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hscale : Fintype.card X ≤ C * b^2 := by
    unfold C
    rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨K, hk, hcharge⟩ := exists_charge X c (2 * C * Fintype.card X) hη
  let E := C * (Fintype.card X + a)^2 + (Fintype.card (Finset X) + 1 : ℝ) * K
  filter_upwards [eventually_mul_gt hδ (Fintype.card (Finset X)),
    eventually_enough hη (width F) E, eventually_gt_atTop 0] with n hl hnet hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have plan (z : Many F n δ) := exists_plan z.val
    (show Fintype.card (Finset X) < (large z.val).card by exact_mod_cast hl.trans_le z.property)
  choose p hp hcount hspec using plan
  let R := fun (z : Many F n δ) => Capped z.val (p z) (n * (a + b))
  have hz : Many F n δ ↪ (Fin n → Obs F) := Function.Embedding.subtype _
  obtain ⟨D, hd⟩ := round_table R (n * width F)
    (mul_nonneg hn'.le (width_nonneg _)) (width_bound hz)
    (capped_lower h ha hc hb hC hscale hk (δ := δ) rfl hη hn' hcharge hnet
      Subtype.val p (fun z => z.property) hp hcount)
  refine ⟨D, fun s hs => ?_⟩
  let z : Many F n δ := ⟨s, hs⟩
  obtain ⟨u, hcost, hu⟩ := hd z
  exact ⟨u, hspec z u (D u) hu, hcost, fun i => (hu i).1⟩

end

end TruthMines.Results.CompressionRate
