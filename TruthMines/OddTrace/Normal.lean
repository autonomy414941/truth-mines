module

public import TruthMines.OddTrace.Field
public import TruthMines.OddTrace.EvenMap

/-!
# The even algebra of the original field trace

A rational change of variables puts the original form into
⟨1,1,−5,−N,−5NΔ,−1⟩. It is valid over every extension.
The even Clifford algebra is computed from the actual trace form.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

variable {F : Type*} [Field F] [CharZero F]

/-- Six rational coordinates, with a vector of norm −1 distinguished. -/
def normal (F : Type*) [Field F] [CharZero F] (N : ℕ) (h : 0 < N) :
    Six F ≃ₗ[F] (Fin 5 → F) × F where
  toFun v := (![v 0 + 5 * c N F * v 1, v 2 + 5*v 3, 2*v 3,
    v 4 + 5*((H N : F) - K N)*v 5/L N,2*v 5/L N],v 0 - 5 * c N F * v 1)
  invFun w := ![(w.1 0+w.2)/2,(w.1 0-w.2)/(10*c N F),
    w.1 1 - 5*w.1 2/2, w.1 2/2,
    w.1 3 - 5*((H N : F)-K N)*w.1 4/2, (L N : F)*w.1 4/2]
  left_inv v := by
    have hl : (L N : F) ≠ 0 := L_ne h
    have hc : c N F ≠ 0 := c_ne h
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv w := by
    have hl : (L N : F) ≠ 0 := L_ne h
    have hc : c N F ≠ 0 := c_ne h
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> field_simp <;> ring
    · simp
      field_simp
      ring
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp <;> ring
    · simp; ring
  map_smul' a x := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp <;> ring
    · simp; ring

def normalForm (F : Type*) [Field F] (N : ℕ) :=
  Spin.six (N : F) (-(5 : F) * N * Δ N)

/-- A quadratic form whose evaluation is literally the field trace. -/
def traceForm (F : Type*) [Field F] [CharZero F] (N : ℕ) (h : 0 < N) :
    QuadraticForm F (Six F) := (normalForm F N).comp (normal F N h).toLinearMap

theorem trace_eval {N : ℕ} (h : 0 < N) (v : Six F) :
    traceForm F N h v = tr N v := by
  change normalForm F N (normal F N h v) = _
  rw [normalForm, Spin.six_apply,tr_expand,trace_binary h]
  simp [normal]
  ring

def evenNormal (F : Type*) [Field F] [CharZero F] (N : ℕ) (h : 0 < N) :
    CliffordAlgebra.even (traceForm F N h) ≃ₐ[F] CliffordAlgebra.even (normalForm F N) :=
  Spin.evenEquiv ⟨normal F N h,fun _ => rfl⟩

end

end TruthMines.OddTrace
