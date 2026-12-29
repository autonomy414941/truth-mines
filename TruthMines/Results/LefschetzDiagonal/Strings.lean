module

public import TruthMines.Results.LefschetzDiagonal.Statement

/-! Extensionality and homogeneous maps on strings. -/

public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

theorem Shift.powers {d k : ℤ} {x : V} (h : Shift G d T) (i : ℕ) (hx : x ∈ G k) :
    (T^i) x ∈ G (k+d*i) := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', End.mul_apply]
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact h _ _ ih

theorem Shift.scalePowers {d : ℤ} (h : Shift G d T) (i : ℕ) (b : ℚ) :
    Shift G (d*i) (b • (T^i)) := by
  intro k x hx
  rw [LinearMap.smul_apply]
  exact (G _).smul_mem _ (h.powers i hx)

theorem Bottom.degree {u : V} {w : ℕ} (hu : Bottom G L w u)
    (h : Strings n G L) (i : ℕ) : (L^i) u ∈ G (2*(i : ℤ)-w) := by
  rw [show 2*(i : ℤ)-w = -(w : ℤ)+2*i by omega]
  exact h.raises.powers i hu.1

theorem Bottom.above {u : V} {w i : ℕ} (hu : Bottom G L w u) (hi : w < i) :
    (L^i) u = 0 := by
  rw [show i = (i-(w+1))+(w+1) by omega, pow_add, End.mul_apply, hu.2, map_zero]

theorem Strings.bound (h : Strings n G L) {k : ℤ} {S : Submodule ℚ V}
    (hp : ∀ w ≤ n, ∀ i ≤ w, ∀ u, Bottom G L w u → k = 2*(i : ℤ)-w → (L^i) u ∈ S) :
    G k ≤ S := by
  apply (h.spans k).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, i, hi, u, hu, hk, rfl⟩
  exact hp w hw i hi u hu hk

theorem Strings.ext (h : Strings n G L) {R S : End ℚ V}
    (eq : ∀ w ≤ n, ∀ i ≤ w, ∀ u, Bottom G L w u → R ((L^i) u) = S ((L^i) u)) :
    R = S := by
  have he : (⨆ k, G k) ≤ LinearMap.eqLocus R S :=
    iSup_le fun _ => h.bound fun w hw i hi u hu _ =>
      LinearMap.mem_eqLocus.mpr (eq w hw i hi u hu)
  rw [h.total] at he
  exact LinearMap.ext fun x => LinearMap.mem_eqLocus.mp (he (Submodule.mem_top (x := x)))

theorem Strings.shift (h : Strings n G L) {R : End ℚ V} {d : ℤ}
    (hp : ∀ w ≤ n, ∀ i ≤ w, ∀ u, Bottom G L w u →
      R ((L^i) u) ∈ G (2*(i : ℤ)-w+d)) : Shift G d R := by
  intro k x hx
  have he : G k ≤ Submodule.comap R (G (k+d)) := by
    apply h.bound
    intro w hw i hi u hu hk
    rw [hk]
    exact hp w hw i hi u hu
  exact he hx

end TruthMines.Results.LefschetzDiagonal
