module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.BlockValues
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwistPair

/-!
# Polarizability on the Witt-index-two side of the pencil

Two rational hyperbolic planes give a rational orthogonal basis
with the first two vectors of norm one. The last two norms are
negative by the binary determinant identity.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

open TruthMines.MixedRamification.KS

def orth (h k : ℕ) : Six →ₗ[ℚ] Six where
  toFun x := ![x 0+x 2,(x 0-x 2)/1056,x 1+x 3,(x 1-x 3)/(73568*h),
    x 4 - (d k : ℚ)*x 5,(c k : ℚ)*x 5]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro t x
    funext i
    fin_cases i <;> simp <;> ring

theorem c_pos (k : ℕ) : 0 < (c k : ℚ) := by
  unfold c
  push_cast
  positivity

theorem orth_injective (h k : ℕ) (hh : 0 < h) : Function.Injective (orth h k) := by
  have h₀ := (c_pos k).ne'
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have h₁ := congrFun hx 0
  have h₂ := congrFun hx 1
  have h₃ := congrFun hx 2
  have h₄ := congrFun hx 3
  have h₅ := congrFun hx 4
  have h₆ := congrFun hx 5
  simp [orth,hh.ne',h₀] at h₁ h₂ h₃ h₄ h₅ h₆
  funext i
  fin_cases i <;> simp <;> grind

def diag (k : ℕ) : Fin 6 → ℚ :=
  ![1,1,-1,-1,-(c k : ℚ),-(c k : ℚ)*(5*(c k : ℚ)^2 - (d k : ℚ)^2)]

theorem orth_value (h k : ℕ) (hh : 0 < h) (x : Six) :
    form ℚ (R h k) (orth h k x) = ∑ i : Fin 6, diag k i * (x i)^2 := by
  have hn : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [partner_apply]
  simp [orth,diag,Fin.sum_univ_succ]
  field_simp
  ring

theorem signature (h k : ℕ) (hh : 0 < h) :
    Nonempty (SignatureBasis (form ℚ (R h k))) := by
  have hi := orth_injective h k hh
  let e := LinearEquiv.ofBijective (orth h k)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let f := Pi.basisFun ℚ (Fin 6)
  let b := f.map e
  have he (i : Fin 6) : form ℚ (R h k) (b i) = diag k i := by
    change form ℚ (R h k) (orth h k (f i)) = _
    rw [orth_value h k hh,Finset.sum_eq_single i]
    · simp [f]
    · intro j _ hj
      simp [f,hj]
    · simp
  refine ⟨⟨b,he 0,he 1,?_,?_⟩⟩
  · intro i hi hj
    have hg : 5*(c k : ℚ)^2 - (d k : ℚ)^2 = 2023120 * (factor k : ℚ) := by
      exact_mod_cast second_factor k
    have hv := factor_pos k
    have hc := c_pos k
    rw [he]
    fin_cases i <;> simp [diag,hg] at *
    all_goals positivity
  · intro i j hij
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
    change form ℚ (R h k) (orth h k (f i) + orth h k (f j)) -
      form ℚ (R h k) (orth h k (f i)) - form ℚ (R h k) (orth h k (f j)) = 0
    rw [← map_add,orth_value h k hh,orth_value h k hh,orth_value h k hh,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l = i
    · subst l
      simp [f,hij]
    · simp [f,Pi.single_apply,hl]

end Pencil

end Bend

end

end TruthMines.ElevenTwist
