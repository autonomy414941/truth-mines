module

public import TruthMines.Results.SquarefreeBoxes.Spacing
public import TruthMines.Results.SquarefreeBoxes.Grid

/-! # Clusters on a single good fibre -/

@[expose] public section

open Real Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {τ ι : Type}

def overCentre (p : Poly τ) : Poly (Option τ) :=
  p.map (rename some).toRingHom

lemma centre_eq (p : Poly τ) (t : τ → ℕ) (y : Option ι → ℕ) :
    fibre (overCentre p) (arrange t y ∘ Sum.inl) = fibre p t := by
  simp only [fibre, atBase, overCentre, Polynomial.map_map]
  congr 1
  ext i
  · simp
  · change aeval (fun i => ((arrange t y (.inl i) : ℕ) : ℤ))
      (rename some (X i)) = aeval (fun j => (t j : ℤ)) (X i)
    rw [rename_X, aeval_X, aeval_X]
    rfl

variable [Fintype τ] [Fintype ι]

theorem cluster_grid {P : MvPolynomial (Option τ ⊕ ι) ℚ} (hP : P ≠ 0) :
    ∃ (q : MvPolynomial τ ℚ) (d : ℕ), q ≠ 0 ∧
    ∀ (t : τ → ℕ), aeval (point t) q ≠ 0 → ∀ s : Finset ℕ, d < #s →
      ∃ y : Option ι → ℕ, (∀ i, y i ∈ s) ∧ (∀ j, gap (arrange t y) none j ≠ 0) ∧
        aeval (point (arrange t y)) P ≠ 0 := by
  classical
  let G : MvPolynomial (Option τ ⊕ ι) ℚ :=
    P * ∏ j : ι, (X (Sum.inr j) - X (Sum.inl none))
  have hg : G ≠ 0 := mul_ne_zero hP (prod_ne_zero_iff.mpr fun _ _ =>
    sub_ne_zero.mpr (X_injective.ne (by simp)))
  obtain ⟨q,d,hq,h⟩ := grid_fibres hg
  refine ⟨q,d,hq,?_⟩
  intro t ht s hs
  obtain ⟨y,hy,hy'⟩ := h t ht s hs
  unfold G at hy'
  rw [map_mul, map_prod] at hy'
  obtain ⟨hn,hd⟩ := mul_ne_zero_iff.mp hy'
  refine ⟨y,hy,fun j => ?_,hn⟩
  have he := prod_ne_zero_iff.mp hd j (mem_univ _)
  rw [map_sub, aeval_X, aeval_X] at he
  intro hz
  apply he
  change ((arrange t y (.inr j) : ℕ) : ℚ) - (arrange t y (.inl none) : ℕ) = 0
  exact_mod_cast (show ((arrange t y (.inr j) : ℕ) : ℤ) - (arrange t y (.inl none) : ℕ) = 0 from hz)

/-- All samples share a residue. The private divisor can vary freely. -/
def InClass (p : Poly τ) (t : τ → ℕ) (b : ℕ) (H Z : ℝ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ H) ∧
  (∀ i ∈ s, ∀ j ∈ s, (b : ℤ) ∣ (i : ℤ) - j) ∧
  ∀ i ∈ s, ∃ g : ℕ, Detection (fibre p t) b g i ∧ Z < (b : ℝ) * g

variable [Nonempty ι]

theorem cluster_bound (p : Poly τ) {ε : ℝ}
    (hk : Fintype.card (Option τ) + (2 : ℝ) ≤ Fintype.card ι * ε) :
    ∃ (q : MvPolynomial τ ℚ) (d : ℕ) (H₀ : ℝ), q ≠ 0 ∧
      ∀ H : ℝ, 1 ≤ H → H₀ ≤ H →
      ∀ t : τ → ℕ, Inside H t → aeval (point t) q ≠ 0 →
      ∀ (b : ℕ) (Z : ℝ), 0 < b → (b : ℝ) ≤ H → 0 < Z →
      ∀ s, InClass p t b H Z s → (∀ i ∈ s, ∀ j ∈ s, |(i : ℝ) - j| ≤ Z / H ^ ε) → #s ≤ d := by
  classical
  obtain ⟨H₀,P,hP,he⟩ := generic_estimate (family (overCentre p) none (ι := ι))
  obtain ⟨q,d,hq,hs⟩ := cluster_grid hP
  refine ⟨q,d,H₀,hq,?_⟩
  intro H hH h₀ t ht hqt b Z hb hb' hZ s h hd
  by_contra! hsize
  obtain ⟨y,hy,hneq,hn⟩ := hs t hqt s hsize
  let x := arrange t y
  have hx : Inside H x := by
    rintro ((_ | i) | j)
    · exact h.1 _ (hy none)
    · exact ht i
    · exact h.1 _ (hy (some j))
  choose g hhit hlarge using fun j : ι => h.2.2 _ (hy (some j))
  have hsample : Sample (overCentre p) none x b g := by
    refine ⟨fun i => (hx i).1, hb, hneq, fun j => h.2.1 _ (hy (some j)) _ (hy none), ?_⟩
    intro j
    unfold x
    rw [centre_eq]
    exact hhit j
  obtain ⟨j,hj⟩ := hsample.spacing hH hZ hk hb' hx hlarge (he H h₀ x hx hn)
  apply hj.not_ge
  simpa only [gap, x, arrange, Int.cast_sub, Int.cast_natCast] using hd _ (hy (some j)) _ (hy none)

end SquarefreeBoxes
