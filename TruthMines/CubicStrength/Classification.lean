import TruthMines.CubicStrength.Descent
import TruthMines.CubicStrength.Extension
import TruthMines.CubicStrength.Field
import TruthMines.CubicStrength.Pairing

/-! The precise field condition for stability of cubic strength in characteristic
greater than three, with a quantitative counterexample on a fixed field. -/

open Module MvPolynomial TruthMines.InseparableSlice TruthMines.SliceBoundary

namespace TruthMines.CubicStrength

noncomputable section

variable {K : Type} [Field K]

/-- Strength after extension to the algebraic closure, by mapping coefficients. -/
def geometric {ι : Type} (P : MvPolynomial ι K) : ℕ :=
  strength (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

/-- A single field-dependent linear comparison for homogeneous cubic forms. -/
def Stable (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι K),
    P.IsHomogeneous 3 → strength P ≤ C * geometric P

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem bounds (hp : 3 < p) (h : ¬ ∃ b : List K, Generates p b) (m : ℕ) :
    ∃ P : MvPolynomial (Fin (p^(3*m))) K, P.IsHomogeneous 3 ∧
      p^(3*m) ≤ 2 * strength P ∧ geometric P * 32^m ≤ p^(3*m) * 27^m := by
  let E := AlgebraicClosure K
  obtain ⟨t,ht,hd⟩ := independent_roots (E := E) h (3*m)
  let L := IntermediateField.adjoin K (Set.range t)
  have he : finrank K L = p^(3*m) := hd
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (he.symm ▸
    (show 0 < p^(3*m) from pow_pos (by omega) _))
  let b := (finBasis K L).reindex (finCongr he)
  obtain ⟨D,hD⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  let T := table D (fun i => (b i : E))
  refine ⟨cubic T,homogeneous T,?_,?_⟩
  · simpa only [Fintype.card_fin] using half hp L D hD b
  · obtain ⟨U,hc,hu⟩ := extension t ht D (fun i => (b i : E)) (fun i => (b i).property)
    rw [geometric, map_cubic]
    have hv (x) (hx : x ∈ U) : eval x (cubic (changeField T)) = 0 :=
      (eval_cubic _ _).trans (hu _ hx _ hx _ hx)
    exact (Nat.mul_le_mul_right _ ((strength_le hp (homogeneous _) U hv).trans hc)).trans
      (tail_bound m p (by omega))

theorem failure (hp : 3 < p) (h : ¬ ∃ b : List K, Generates p b) (C : ℕ) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin N) K), P.IsHomogeneous 3 ∧ C * geometric P < strength P := by
  let k := 2*C
  let m := 5*k
  have he : k * 27^m < 32^m := by
    calc
      _ < 2^k * 27^m := Nat.mul_lt_mul_of_pos_right k.lt_two_pow_self (by positivity)
      _ = (2 * 27^5)^k := by rw [mul_pow, ← pow_mul]
      _ ≤ (32^5)^k := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul]
  obtain ⟨P,hP,hg,hu⟩ := bounds hp h m
  refine ⟨_,P,hP,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 2)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (32^m))
  calc
    _ = k * (geometric P * 32^m) := by unfold k; simp only [mul_assoc]
    _ ≤ k * (p^(3*m) * 27^m) := Nat.mul_le_mul_left _ hu
    _ = p^(3*m) * (k * 27^m) := mul_left_comm _ _ _
    _ < p^(3*m) * 32^m := Nat.mul_lt_mul_of_pos_left he (pow_pos (by omega) _)
    _ ≤ _ := Nat.mul_le_mul_right _ hg

/-- Stability in each fixed field is equivalent to finite generation over
the subfield of p-th powers. -/
theorem classification (hp : 3 < p) : Stable K ↔ ∃ b : List K, Generates p b := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra h
    obtain ⟨_,P,hP,he⟩ := failure hp h C
    exact he.not_ge (hC _ P hP)
  · rintro ⟨b,hb⟩
    exact ⟨3^(b.length+1),fun _ _ _ h => comparison hp b hb h⟩

/-- Counterexamples over the same field for every proposed constant. Even
unrestricted polynomials of degree at most two cannot generate the cubic
in the proposed budget. This includes the span of proper partial derivatives. -/
theorem counterexample (p : ℕ) [Fact p.Prime] (hp : 3 < p) (C : ℕ) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin N) (RationalField p)), P.IsHomogeneous 3 ∧
      C * geometric P < strength P ∧
      ∀ (r : ℕ), r ≤ C * geometric P →
        ∀ G : Fin r → MvPolynomial (Fin N) (RationalField p),
          (∀ i, (G i).totalDegree ≤ 2) → P ∉ Algebra.adjoin (RationalField p) (Set.range G) := by
  obtain ⟨N,P,hP,he⟩ := failure hp (not_generated p) C
  exact ⟨N,P,hP,he,fun _ hr G hd ha => he.not_ge ((generators_bound hp hP G hd ha).trans hr)⟩

end
end TruthMines.CubicStrength
