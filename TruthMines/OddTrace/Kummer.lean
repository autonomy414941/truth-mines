module

public import TruthMines.OddTrace.Twisted

/-!
# An explicit isometric embedding into the generalized Kummer space

The last negative coefficient is an integer. The map below works for
every positive parameter, independently of its ramification.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

def kummer (m : ℤ) (y : Fin 7 → ℚ) :=
  2*y 0*y 1 + 2*y 2*y 3 + 2*y 4*y 5 - (m : ℚ)*y 6^2

def m (N : ℕ) : ℤ := 2*K N*L N*Δ N

theorem m_pos {N : ℕ} (h : 0 < N) : 0 < m N :=
  mul_pos (mul_pos (mul_pos (by decide) (K_pos h)) (L_pos h)) (Δ_pos h)

def embedding (N : ℕ) : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x 2,10*x 3,c N ℚ*(10*x 1+C N (x 4) (x 5)),(10*x 1-C N (x 4) (x 5))/2,
    x 0-5*x 1, -5*c N ℚ*(x 0-5*x 1)/2,D N (x 4) (x 5)/L N]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [C,D,A,B,u,v] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [C,D,A,B,u,v] <;> ring

theorem embedding_eval {N : ℕ} (h : 0 < N) (x : Six ℚ) :
    kummer (m N) (embedding N x) = twisted N x := by
  have hl : (L N : ℚ) ≠ 0 := L_ne h
  rw [twisted_expand h]
  simp [kummer,m,embedding,c]
  field_simp
  ring

theorem embedding_injective {N : ℕ} (h : 0 < N) : Function.Injective (embedding N) := by
  have hz (x : Six ℚ) (e : embedding N x = 0) : x = 0 := by
    have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    have h₂ := congrFun e 2
    have h₃ := congrFun e 3
    have h₄ := congrFun e 4
    have h₆ := congrFun e 6
    simp [embedding, c_ne (F := ℚ) h, div_eq_zero_iff, L_ne (F := ℚ) h] at h₀ h₁ h₂ h₃ h₄ h₆
    have hx : x 1 = 0 := by linarith only [h₂,h₃]
    have hc : C N (x 4) (x 5) = 0 := by linarith only [h₂,hx]
    obtain ⟨h₅,h₇⟩ := CD_kernel h hc h₆
    funext i
    fin_cases i <;> simp [h₀,h₁,hx,h₅,h₇]
    linarith only [h₄,hx]
  exact fun x y he => sub_eq_zero.mp (hz (x-y) (by rw [map_sub,he,sub_self]))

theorem partner {N : ℕ} (h : 0 < N) :
    ∃ m : ℤ, 0 < m ∧ ∃ f : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ),
      Function.Injective f ∧ ∀ x, kummer m (f x) = twisted N x :=
  ⟨m N, m_pos h, embedding N, embedding_injective h, embedding_eval h⟩

end

end TruthMines.OddTrace
