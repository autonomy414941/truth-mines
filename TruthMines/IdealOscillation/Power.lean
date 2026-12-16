module

public import TruthMines.IdealOscillation.Tokens

/-!
# Membership in each ordinary power

Transfer a factorization of the auxiliary monomial. It suffices that
the substitution respects addition and takes every first-power
divisor into the new ideal.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open StanleyPowers

private theorem substitute {X Y : Type} {D : Set (X → ℕ)} {E : Set (Y → ℕ)}
    (f : (X → ℕ) → Y → ℕ) (h : ∀ x y, f (x+y) = f x + f y)
    (k : ℕ) {z : X → ℕ} (hz : z ∈ ordinary D k)
    (hf : ∀ x ∈ D, x ≤ z → f x ∈ E) : f z ∈ ordinary E k := by
  induction k generalizing z with
  | zero => exact Set.mem_univ _
  | succ k ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    exact ⟨f x,hf x hx (fun _ => Nat.le_add_right _ _),f y,
      ih hy (fun w hw he => hf w hw (fun i => (he i).trans (Nat.le_add_left _ _))),
      (h x y).symm⟩

private theorem power_up {X : Type} {D : Set (X → ℕ)} (hu : Upper D) (k : ℕ) :
    Upper (ordinary D k) := by
  cases k with
  | zero => exact fun _ _ _ _ => Set.mem_univ _
  | succ k =>
    rintro _ ⟨x,hx,y,hy,rfl⟩ z hl
    have he (i) : x i + y i ≤ z i := hl i
    refine ⟨z-y,hu _ hx _ (fun i => ?_),y,hy,?_⟩
    · change x i ≤ z i - y i
      have := he i
      omega
    funext i
    exact Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (he i))

variable {W : Type} [Fintype W] [DecidableEq W] (J : Marker W)

theorem power_iff (k : ℕ) (x : Exp W) : x ∈ ordinary (ideal J) k ↔ Rule J k x := by
  constructor
  · intro h
    induction k generalizing x with
    | zero => exact rule_zero J x
    | succ k ih =>
      obtain ⟨y,hy,z,hz,rfl⟩ := h
      rw [Nat.add_comm k 1]
      exact rule_add J hy (ih _ hz)
  intro h
  have ht := Token.test_mem h.1
  apply power_up (ideal_ok J).2.2 k _ _ x (Token.send_le k x)
  exact substitute (Token.send x) (Token.send_add x) k ht (fun _ => Token.factor J h)

end TruthMines.IdealOscillation
