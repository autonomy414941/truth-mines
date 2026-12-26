module

public import TruthMines.Results.CyclicTripleBasis.Planes
public import TruthMines.Results.CyclicTripleBasis.Digit

/-! # Image bounds in linear blocks -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type} {N C R : ℕ}

def linPoint (p : Fin 3 → ℕ) (d : T → Col) (i : T) (x : Fin N) (j : Fin 3) : ZMod (p j) :=
  ((![ (d i).m, (d i).a, (d i).b ] j * dig x : ℤ) : ZMod (p j))

theorem lin_injective (s : Scale C R) {p : Fin 3 → ℕ} (hp : ∀ i, s.PrimeRow (p i))
    {d : T → Col} (hd : Independent d)
    (hc : ∀ i j k, complexity (triMat (d i) (d j) (d k)) ≤ C)
    (i j k : T) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (sums (linPoint (N := s.N) p d) i j k) := by
  rintro ⟨u, v, w⟩ ⟨x, y, z⟩ he
  have H := tri_decode s (d i) (d j) (d k) (p := p 0) (q := p 1) (r := p 2)
    ⟨hd i j k hij hik hjk, hc i j k, Or.inl (hp 0).row⟩ (hp 1).row (hp 2).row
    _ _ _ (delta_small u x) (delta_small v y) (delta_small w z)
    (row3_dvd (congrFun he 0)) (row3_dvd (congrFun he 1)) (row3_dvd (congrFun he 2))
  simpa using H

theorem lin_flat (p : Fin 3 → ℕ) (d : T → Col) (i w : T) :
    (outputs (overlap (linPoint (N := N) p d) i i w)).card ≤ (2 * N) ^ 2 := by
  let code (x : Fin N × Fin N × Fin N × Fin N) :=
    (diffCode x.1 x.2.1, diffCode x.2.2.1 x.2.2.2)
  rw [show (2 * N) ^ 2 = Fintype.card (Fin (2 * N) × Fin (2 * N)) by
    simp [Fintype.card_prod, pow_two]]
  apply outputs_bound _ code
  intro x y he
  obtain ⟨h, g⟩ := Prod.mk.inj he
  have hh := diffCode_eq h
  have hg := diffCode_eq g
  unfold delta at hh hg
  ext j
  simp only [overlap, Pi.add_apply, Pi.sub_apply, linPoint, ← Int.cast_sub, ← Int.cast_add,
    ← mul_sub, hh, hg]

private lemma pair_lin (p : Fin 3 → ℕ) (d : T → Col) {i : T × T} (h : Aligned d i)
    {x y : Fin N × Fin N} (he : sumCode x = sumCode y) (j : Fin 3) (hj : j ≠ 2) :
    pairSum (linPoint p d) i x j = pairSum (linPoint p d) i y j := by
  have H := sumCode_eq he
  fin_cases j <;> first | contradiction |
    simp [pairSum, linPoint, h.1, h.2, ← Int.cast_add, ← mul_add, H]

theorem lin_joint (p : Fin 3 → ℕ) [NeZero (p 2)] (d : T → Col) {i : ThreePairs T}
    (h₁ : Aligned d i.1) (h₂ : Aligned d i.2.1) (h₃ : Aligned d i.2.2) :
    (outputs (concurrence (linPoint (N := N) p d) i)).card ≤ (2 * N) ^ 3 * p 2 ^ 2 := by
  let f := concurrence (linPoint (N := N) p d) i
  let code (x : ThreePairs (Fin N)) :=
    (sumCode x.1, sumCode x.2.1, sumCode x.2.2, (f x).1 2, (f x).2 2)
  rw [show (2 * N) ^ 3 * p 2 ^ 2 =
      Fintype.card (Fin (2 * N) × Fin (2 * N) × Fin (2 * N) × ZMod (p 2) × ZMod (p 2)) by
        simp [Fintype.card_prod, ZMod.card]; ring]
  apply outputs_bound _ code
  intro x y he
  simp only [code, Prod.mk.injEq] at he
  obtain ⟨a, b, c, e, g⟩ := he
  apply Prod.ext
  · ext j
    by_cases hj : j = 2
    · subst j
      exact e
    · exact congrArg₂ (· - ·) (pair_lin p d h₁ a j hj) (pair_lin p d h₃ c j hj)
  · ext j
    by_cases hj : j = 2
    · subst j
      exact g
    · exact congrArg₂ (· - ·) (pair_lin p d h₂ b j hj) (pair_lin p d h₃ c j hj)

end TruthMines.Results.CyclicTripleBasis
