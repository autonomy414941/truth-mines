module

public import TruthMines.Results.UnitLengths.Rational
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Linarith

/-!
# Specialization of a squared length

Choose a rational basis among the logarithms. A linear assignment
on the logarithms specializes all polynomial identities because this
basis is algebraically independent. Only homogeneous quadratics
are needed here.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {S : Set K}

/-- Linear independence suffices for algebraic independence on the given set. -/
def FreeLogs (S : Set K) : Prop :=
  ∀ T : Set K, T ⊆ S → LinearIndependent ℚ (Subtype.val : T → K) →
    AlgebraicIndependent ℚ (Subtype.val : T → K)

lemma express {T : Set K} (f : K →ₗ[ℚ] ℚ) (z : K) (hz : z ∈ Submodule.span ℚ T) :
    ∃ P : MvPolynomial T ℚ, aeval (Subtype.val : T → K) P = z ∧
      aeval (fun t : T => f t) P = f z := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact ⟨X (⟨z,hz⟩ : T),aeval_X _ _,aeval_X _ _⟩
  | zero => exact ⟨0,map_zero _,by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨P,hP,hP'⟩ := hz
    obtain ⟨Q,hQ,hQ'⟩ := hw
    exact ⟨P+Q,by rw [map_add,hP,hQ],by rw [map_add,hP',hQ',map_add]⟩
  | smul a z _ hz =>
    obtain ⟨P,hP,hP'⟩ := hz
    exact ⟨a • P,by rw [map_smul,hP],by rw [map_smul,hP',map_smul]⟩

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma FreeLogs.squares (h : FreeLogs S) (a : X → K) (b : Y → K)
    (ha : ∀ i, a i ∈ Submodule.span ℚ S) (hb : ∀ j, b j ∈ Submodule.span ℚ S)
    (he : ∑ i, (a i)^2 = ∑ j, (b j)^2) (f : K →ₗ[ℚ] ℚ) :
    (fun i => f (a i)) ⬝ᵥ (fun i => f (a i)) =
    (fun j => f (b j)) ⬝ᵥ (fun j => f (b j)) := by
  obtain ⟨T,ht,hs,hi⟩ := exists_linearIndependent ℚ S
  rw [← hs] at ha hb
  choose P hP hP' using fun i => express f (a i) (ha i)
  choose Q hQ hQ' using fun j => express f (b j) (hb j)
  have eq : ∑ i, (P i)^2 = ∑ j, (Q j)^2 := by
    apply (algebraicIndependent_iff_injective_aeval.mp (h T ht hi))
    simpa only [map_sum,map_pow,hP,hQ] using he
  simpa only [map_sum,map_mul,hP',hQ',sq,dotProduct] using
    congrArg (aeval (fun t : T => f t)) eq

lemma FreeLogs.paired (h : FreeLogs S) (a : X → K) (b : Y → K)
    (ha : ∀ i, a i ∈ Submodule.span ℚ S) (hb : ∀ j, b j ∈ Submodule.span ℚ S)
    (he : ∑ i, (a i)^2 = ∑ j, (b j)^2) : Paired a b := by
  intro f g
  let u := fun i => f (a i)
  let v := fun i => g (a i)
  let w := fun j => f (b j)
  let z := fun j => g (b j)
  have hf : u ⬝ᵥ u = w ⬝ᵥ w := h.squares a b ha hb he f
  have hg : v ⬝ᵥ v = z ⬝ᵥ z := h.squares a b ha hb he g
  have hm : (u+v) ⬝ᵥ (u+v) = (w+z) ⬝ᵥ (w+z) := h.squares a b ha hb he (f+g)
  simp only [add_dotProduct,dotProduct_add,dotProduct_comm v u,dotProduct_comm z w] at hm
  change u ⬝ᵥ v = w ⬝ᵥ z
  linarith

end TruthMines.Results.UnitLengths
