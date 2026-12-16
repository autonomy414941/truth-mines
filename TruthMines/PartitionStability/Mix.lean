import TruthMines.PartitionStability.Regular
import TruthMines.PartitionStability.Systems
import Mathlib.Algebra.MvPolynomial.Funext

/-!
Mix several ground-field blocks into each slot. Each constraint with
extension-field values produces one polynomial row per basis coordinate.
-/

open Finset Module MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K E I ι A : Type} [Field K] [Field E] [Algebra K E] [Fintype I] [Fintype ι]
  {n : ℕ}

def mix (w : I → E) (x : Fin n → I × ι → K) (i : Fin n) (j : ι) :=
  ∑ b, x i (b,j) • w b

def spec (y : Fin n → I × ι → MvPolynomial V K) (z : V → K) (i : Fin n) (j : I × ι) :=
  eval z (y i j)

theorem mixed_row (w : I → E) (c : Cut n ι E) (x : Fin n → I × ι → K)
    (d : E →ₗ[K] K) (v : I × ι → K) :
    d (c.eval (mix w (Function.update x c.last v))) =
      ∑ j : I × ι, d (c.row (mix w x) j.2 * w j.1) * v j := by
  have he : mix w (Function.update x c.last v) =
      Function.update (mix w x) c.last (fun i => ∑ b, v (b,i) • w b) := by
    funext k i
    by_cases h : k = c.last <;> simp [h,mix]
  rw [he, c.linear, Fintype.sum_prod_type, sum_comm (f := fun b i =>
    d (c.row (mix w x) i * w b) * v (b,i))]
  simp only [map_sum,mul_sum, mul_smul_comm, map_smul, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_comm _ _

theorem poly_row (w : I → E) (c : Cut n ι E) (y : Fin n → I × ι → MvPolynomial V K)
    (d : E →ₗ[K] K) :
    ∃ M : I × ι → MvPolynomial V K, ∀ v, ∑ j, M j * v j = 0 →
      ∀ z, d (c.eval (mix w (spec (Function.update y c.last v) z))) = 0 := by
  have hx (i : Fin n) (j : ι) : Regular (fun z => mix w (spec y z) i j) :=
    Regular.sum _ (fun b z => eval z (y i (b,j)) • w b) fun b => .basic _ _
  choose M hM using fun j : I × ι =>
    Regular.coord d ((Regular.row c _ hx j.2).mul (Regular.const (w j.1)))
  refine ⟨M,fun v hv z => ?_⟩
  have he : spec (Function.update y c.last v) z =
      Function.update (spec y z) c.last (fun j => eval z (v j)) := by
    funext i j
    by_cases h : i = c.last <;> simp [spec,h]
  rw [he,mixed_row]
  simpa only [map_sum,map_mul,hM,map_zero] using congrArg (eval z) hv

theorem chart [FiniteDimensional K E] [Fintype A] (w : I → E) (c : A → Cut n ι E)
    (X : Fin n → I × ι → MvPolynomial V K) :
    ∃ (y : Fin n → I × ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
        (p : Finset (Fin n × I × ι)), (∀ i, q i ≠ 0) ∧
      p.card ≤ Fintype.card A * finrank K E ∧
      (∀ i j, (i,j) ∉ p → y i j = q i * X i j) ∧
      ∀ z a, (c a).eval (mix w (spec y z)) = 0 := by
  let b := finBasis K E
  let l (t : A × Fin (finrank K E)) := (c t.1).last
  let G (t : A × Fin (finrank K E)) (y : Fin n → I × ι → MvPolynomial V K) :=
    ∀ z, b.coord t.2 ((c t.1).eval (mix w (spec y z))) = 0
  have hk : ∀ a x y, (∀ i, i ≤ l a → x i = y i) → G a x → G a y := by
    intro a x y he hx z
    rw [← (c a.1).congr (mix w (spec x z)) _ (fun i hi => by
      funext j
      simp only [mix,spec,he i hi])]
    exact hx z
  obtain ⟨y,q,p,hq,hp,hy,hg⟩ := solve X l G hk
    (fun a x => poly_row w (c a.1) x (b.coord a.2))
  refine ⟨y,q,p,hq,by simpa using hp,hy,fun z a => ?_⟩
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => hg (a,i) z

end
end TruthMines.PartitionStability
