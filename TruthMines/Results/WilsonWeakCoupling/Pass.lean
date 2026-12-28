module

public import TruthMines.Results.WilsonWeakCoupling.Stage

/-!
# Simultaneous choice of strip offset and interpolation for one axis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

variable {r : ℕ} {U : Field L} {Q : Directions} {R B : ℝ} {F : Frame L} {i : Fin 3}

private theorem shifted_average (f : ZMod L → (Fin 3 × Site L) → ℝ) {M : ℝ}
    (hf : ∀ d, ∑ x, f d x ≤ M) (i : Fin 3) :
    ∃ z : ZMod L, ∑ x : Fin 3 × Site L, f (x.2 i+z) x ≤ M := by
  have h : ∑ z : ZMod L, ∑ x : Fin 3 × Site L, f (x.2 i+z) x ≤ ∑ _ : ZMod L, M := by
    rw [Finset.sum_comm]
    apply le_trans (b := ∑ x : Fin 3 × Site L, ∑ d, f d x)
    · exact (Finset.sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (x.2 i))
        (fun d => f d x)).le
    · rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun d _ => hf d
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨z,hz⟩

private theorem select_frame (h : Stage U Q r R B i F) (P : Cut L r) :
    ∃ G : Frame L, ∑ e : Fin 3 × Site L, cost U Q r i G e.1 e.2 ≤ 200000000 * B := by
  let f (d : ZMod L) (e : Fin 3 × Site L) := P.charge U Q i F d e.1 e.2
  have hf (d) : ∑ x, f d x ≤ 93 * B := by
    rw [Fintype.sum_prod_type]
    apply le_trans (b := ∑ _ : Fin 3, 31 * B)
    · exact Finset.sum_le_sum fun j _ => h.charge_sum P d j
    · simp; linarith
  obtain ⟨z,hz⟩ := shifted_average f hf i
  let G := P.interpolate U Q i F z
  let a (e : Fin 3 × Site L) := f (e.2 i+z) e
  let c := B / (L:ℝ)^3
  let b (e : Fin 3 × Site L) := 524288 * (a e + c)
  have hL : 0 < L := NeZero.pos _
  have hc : 0 < c := div_pos h.pos (by positivity)
  have hb (e) : 0 < b e :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (P.charge_nonneg U Q i F _ _ _) hc)
  let Z (e : Fin 3 × Site L) (t : SUN 2) := cost U Q r i (G t) e.1 e.2
  have hi (e) : ∃ S, ∀ t, chord t S ^ 2 * Z e t ≤ b e := by
    obtain ⟨S,hS⟩ := P.cost_bound U Q i F h.step h.center z e.1 e.2
    exact ⟨S, fun t => (hS t).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hc.le) (by norm_num))⟩
  obtain ⟨t,ht⟩ := choose_rotation Z b hb
    (fun e u => cost_le_four U Q h.step i (G u) e.1 e.2) hi
  refine ⟨G t,ht.trans ?_⟩
  have hca : ∑ _ : Fin 3 × Site L, c = 3 * B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, sites, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold c
    field_simp
  change ∑ e, a e ≤ 93 * B at hz
  unfold b
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hca]
  linarith only [hz, h.pos]

theorem Stage.pass (h : Stage U Q r R B i F) (hlen : r ≤ L) :
    ∃ G : Frame L,
      (∀ j ≤ i, delta G (move U Q j G)^2 ≤ 400000000 * B) ∧
      (r = L → ∀ j, delta G ((move U Q j)^[L] G)^2 ≤ (r:ℝ)^2 * (400000000 * B)) := by
  obtain ⟨P⟩ := exists_cut h.step hlen
  obtain ⟨G,hG⟩ := select_frame h P
  have hj (j : Fin 3) : ∑ x, cost U Q r i G j x ≤ 200000000 * B := by
    rw [Fintype.sum_prod_type] at hG
    refine le_trans ?_ hG
    exact Finset.single_le_sum (f := fun k => ∑ x, cost U Q r i G k x)
      (fun k _ => Finset.sum_nonneg fun x _ => cost_nonneg _ _ _ _ _ k x)
      (Finset.mem_univ j)
  refine ⟨G,?_,?_⟩
  · intro j hj'
    rw [delta_sq]
    have h₁ : ∑ x, err U Q G j x ≤ 2 * ∑ x, cost U Q r i G j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold cost
      rw [ite_eq_left hj', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      apply le_add_of_nonneg_right
      unfold turn
      split <;> positivity
    exact h₁.trans (by linarith only [hj j])
  · intro hL j
    have h₁ : ∑ x, turn U Q G j x / (r:ℝ)^2 ≤ 2 * ∑ x, cost U Q r i G j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold cost
      rw [ite_eq_left hL, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      apply le_add_of_nonneg_left
      unfold err
      split <;> positivity
    rw [← Finset.sum_div] at h₁
    rw [delta_sq, mul_comm, ← div_le_iff₀ (by have := h.step; positivity : 0 < (r:ℝ)^2)]
    exact h₁.trans (by linarith only [hj j])

private theorem Stage.advance (h : Stage U Q r R B i F) (hlen : r ≤ L)
    (k : Fin 3) (hk : ∀ j < k, j ≤ i) :
    ∃ G : Frame L, Stage U Q r R (400000000*B) k G := by
  obtain ⟨G,hprev,hhol⟩ := h.pass hlen
  have hp : B ≤ 400000000 * B := by linarith only [h.pos]
  exact ⟨G, h.control, h.pos.trans_le hp, h.step, h.small.trans hp,
    fun hr => (h.large hr).trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _)), h.center,
    fun j hj => hprev j (hk j hj), hhol⟩

/-- Three passes suffice irrespective of the number of sites. -/
theorem smooth (h : Stage U Q r R B 0 F) (hlen : r ≤ L) :
    ∃ G : Frame L, ∀ j, delta G (move U Q j G)^2 ≤ 400000000^3 * B := by
  obtain ⟨_,h₁⟩ := h.advance hlen 1 (by decide)
  obtain ⟨_,h₂⟩ := h₁.advance hlen 2 (by decide)
  obtain ⟨G,hG,_⟩ := h₂.pass hlen
  exact ⟨G, fun j => (hG j (by omega)).trans_eq (by ring)⟩

end TruthMines.WilsonWeakCoupling
