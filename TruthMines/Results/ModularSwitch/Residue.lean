module

public import TruthMines.Results.ModularSwitch.Filtration
public import TruthMines.Results.ModularSwitch.Period

/-!
# A prime-power gate multiplies degree by at most its modulus minus one
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {Ω K ι : Type} [Field K] {p a d : ℕ} [Fact p.Prime] [CharP K p]

namespace Filtration

variable (V : Filtration Ω K)

theorem choose_shift {s : Finset ι} {w : ι → Ω → ℕ}
    (hw : ∀ i ∈ s, ∀ g : ℕ → K, V.mem d (fun x => g (w i x))) (u k : ℕ) :
    V.mem (k*d) (fun x => ((((∑ i ∈ s, w i x) + u).choose k : ℕ) : K)) := by
  simp only [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul]
  apply V.sum
  rintro ⟨e,f⟩ hef
  have he : e+f = k := mem_antidiagonal.mp hef
  have h := V.mul (V.choose_sum hw e) (V.constant (u.choose f : K))
  exact V.mono (by rw [add_zero]; exact Nat.mul_le_mul_right _ (by omega : e ≤ k)) h

/-- An arbitrary function of the residue, with no limit on the number
of terms or the size of the values contributed by each term. -/
theorem residue {s : Finset ι} {w : ι → Ω → ℕ}
    (hw : ∀ i ∈ s, ∀ g : ℕ → K, V.mem d (fun x => g (w i x)))
    (F : ZMod (p^a) → K) :
    V.mem ((p^a-1)*d) (fun x => F ((∑ i ∈ s, w i x : ℕ) : ZMod (p^a))) := by
  let f := fun u : ZMod (p^a) => fun x : Ω =>
    F u * (((∑ i ∈ s, w i x) + (p^a-1-u.val)).choose (p^a-1) : K)
  have he (x : Ω) : ∑ u, f u x = F ((∑ i ∈ s, w i x : ℕ) : ZMod (p^a)) := by
    simp only [f, residue_delta K, mul_ite, mul_one, mul_zero]
    exact Fintype.sum_ite_eq _ _
  simp_rw [← he]
  exact V.sum fun u _ => V.scale _ (V.choose_shift hw _ _)

theorem residue_affine {s : Finset ι} {w : ι → Ω → ZMod (p^a)}
    (hw : ∀ i ∈ s, ∀ g : ZMod (p^a) → K, V.mem d (fun x => g (w i x)))
    (c : ZMod (p^a)) (F : ZMod (p^a) → K) :
    V.mem ((p^a-1)*d) (fun x => F (c + ∑ i ∈ s, w i x)) := by
  have h := V.residue (p := p) (a := a) (d := d) (s := s)
    (w := fun i x => (w i x).val) (fun i hi g => hw i hi (fun z => g z.val))
    (fun v => F (c+v))
  simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using h

end Filtration


end TruthMines.Results.ModularSwitch
