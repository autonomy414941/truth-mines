module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Local
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Scale
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Normal
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Clifford

/-!
# Two odd ramified primes of the trace systems

At three the two components are both M₂ over the division algebra (2,6).
After multiplication by 2 + u the components at five are M₂ over (2,5).
The assertions apply to the full even Clifford algebras of the integral
Gram matrices, over the corresponding completions, for every nonzero
integral rescaling.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Spin

def coordinates (K : Type) [Field K] :
    (Fin 6 → K) ≃ₗ[K] (Fin 5 → K) × K where
  toFun x := (![x 0, x 1, x 2, x 3, x 4], x 5)
  invFun x := ![x.1 0, x.1 1, x.1 2, x.1 3, x.1 4, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

def modelEquiv (K : Type) [Field K] (b c : ℤ) :
    (form K (normal b c)).IsometryEquiv (six (b : K) (c : K)) := by
  refine ⟨coordinates K, fun x => ?_⟩
  change six (b : K) (c : K) (![x 0, x 1, x 2, x 3, x 4], x 5) = _
  rw [six_apply, normal, form_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The centre splits and the two matrix factors have the indicated
division quaternion coefficient algebra. -/
def Ramified (p : ℕ) [Fact p.Prime] (b : ℤ) (q : Sq 6) : Prop :=
  Nonempty (CliffordAlgebra.even (form ℚ_[p] q) ≃ₐ[ℚ_[p]]
    Block (b : ℚ_[p]) × Block (b : ℚ_[p])) ∧
    (∀ x : D (b : ℚ_[p]), x ≠ 0 → IsUnit x)

theorem ramified_of_normal {p : ℕ} [Fact p.Prime] {b c : ℤ} {q : Sq 6}
    (e : Nonempty ((form ℚ_[p] (normal b c)).IsometryEquiv (form ℚ_[p] q)))
    (h₂ : ¬ IsSquare (2 : ZMod p)) (hb : ‖(b : ℚ_[p])‖ = (p : ℝ)⁻¹)
    (h₀ : (b : ℚ_[p]) ≠ 0) {t : ℚ_[p]} (ht : t ≠ 0) (h : 2 * (b : ℚ_[p]) * t^2 = (c : ℚ_[p])) :
    Ramified p b q := by
  obtain ⟨i⟩ := e
  exact ⟨⟨(evenEquiv (i.symm.trans (modelEquiv _ b c))).trans (splitCentre h h₀ ht)⟩,
    Local.quaternion_division h₂ hb⟩

theorem ramified_source : Ramified 3 6 source := by
  obtain ⟨t,e⟩ := Local.minus_five
  have ht : t ≠ 0 := by intro h; rw [h] at e; norm_num at e
  apply ramified_of_normal (source_normal _) Local.residue_three _ _ ht
  · rw [e]
    norm_num
  · simpa using Local.norm_six
  · norm_num

theorem ramified_twist : Ramified 5 5 twist := by
  obtain ⟨t,e⟩ := Local.minus_one
  have ht : t ≠ 0 := by intro h; rw [h] at e; norm_num at e
  apply ramified_of_normal (twist_normal _) Local.residue_five _ _ ht
  · rw [e]
    norm_num
  · simpa using Local.norm_five
  · norm_num

theorem Ramified.scale {p : ℕ} [Fact p.Prime] {b : ℤ} {q : Sq 6}
    (h : Ramified p b q) {m : ℤ} (hm : m ≠ 0) : Ramified p b (m • q) := by
  obtain ⟨⟨e⟩, hd⟩ := h
  exact ⟨⟨(rescaleEquiv (form_scale ℚ_[p] m q) (Int.cast_ne_zero.mpr hm)).trans e⟩, hd⟩

end Spin

end

end TruthMines.MixedRamification
