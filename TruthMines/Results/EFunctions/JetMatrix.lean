module

public import TruthMines.Results.EFunctions.JetBasis

/-! # A nonsingular square matrix of projected jets -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset PowerSeries Filter

variable {d s : ℕ} {F : Fin d → Series} {g : Poly} {A : Matrix (Fin d) (Fin d) Poly}
    {p : Fin d → Poly}

def atOneJet (x : Series) (n : ℕ) := value (derivative^[n] x)

namespace JetBasis

variable (b : JetBasis F s)

include b in
lemma positive (hf : ∀ i, Arithmetic (F i)) (hp : ∃ p, testRow F p = 1) : 0 < s := by
  obtain ⟨p,hp⟩ := hp
  have hh : value (testRow F p) ∈ Submodule.span ℚ (Set.range b.vector) :=
    values_span hf b.spans p 0
  have he := b.expand hh
  rw [hp,show value 1 = 1 by simpa using value_poly 1] at he
  by_contra! h
  have : IsEmpty (Fin s) := ⟨fun i => by have := i.isLt; omega⟩
  simp at he

def matrix (x : Series) (u : Fin s → ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun i j => b.form j (atOneJet x (u i))

theorem nonsingular (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i)) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Fin d → Poly,
      (wronskian (Connection.coordinates g Aᵀ) p).det ≠ 0 →
      (wronskian (Connection.coordinates g Aᵀ) p).det.rootMultiplicity 1 < 2*t →
      ∃ u : Fin s → ℕ, (∀ j, u j ≤ 3*t) ∧ (b.matrix (testRow F p) u).det ≠ 0 := by
  obtain ⟨B,hB⟩ := Finite.exists_le (fun i => (b.index i).2)
  filter_upwards [eventually_ge_atTop (B+d)] with t ht
  intro p hW hK
  let v (i : Fin s) (k : Fin (3*t)) := b.form i (atOneJet (testRow F p) k.val)
  have hv : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    let φ := ∑ i, c i • b.form i
    have hh (k : ℕ) (hk : k < 3*t) : φ (atOneJet (testRow F p) k) = 0 := by
      simpa only [φ, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply,v] using congrFun hc ⟨k,hk⟩
    have he : φ (b.vector j) = 0 := detects_derivatives hs hf hW hK hh
      (b.index j).1 (b.index j).2 (by specialize hB j; omega)
    simpa [φ,LinearMap.sum_apply,b.form_self,mul_ite] using he
  obtain ⟨u,hu⟩ := exists_minor hv
  refine ⟨fun j => (u j).val,fun j => (u j).isLt.le,?_⟩
  rw [← det_transpose]
  exact hu

end JetBasis
end TruthMines.EFunctions
