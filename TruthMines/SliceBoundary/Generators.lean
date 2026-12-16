import TruthMines.SliceBoundary.Primitive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Generators over the subfield of p-th powers give a uniform bound on the number
of generators needed to contain finite sets of algebraic elements. -/

open IntermediateField

namespace TruthMines.SliceBoundary

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Every subfield containing the p-th powers and the given list is the whole field. -/
def Generates (p : ℕ) (b : List K) : Prop :=
  ∀ F : Subfield K, (∀ x : K, x ^ p ∈ F) → (∀ x ∈ b, x ∈ F) → ∀ x : K, x ∈ F

theorem roots {p : ℕ} [ExpChar E p] (b : List K) (hb : Generates p b)
    (L : IntermediateField K E) (e : ℕ)
    (he : ∀ a ∈ b, ∃ y ∈ L, y ^ p ^ e = algebraMap K E a) :
    ∀ x : K, ∃ y ∈ L, y ^ p ^ e = algebraMap K E x := by
  induction e with
  | zero =>
    exact fun x => ⟨_, L.algebraMap_mem x, by simp⟩
  | succ e ih =>
    have hp : ∀ x : K, ∃ y ∈ L, y ^ p ^ e = algebraMap K E x := by
      apply ih
      intro a ha
      obtain ⟨y,hy,hy'⟩ := he a ha
      exact ⟨y^p,pow_mem hy _, by rw [← pow_mul, ← pow_succ', hy']⟩
    let F := (L.toSubfield.map (iterateFrobenius E p (e+1))).comap (algebraMap K E)
    have hs (x : K) : x ^ p ∈ F := by
      obtain ⟨y,hy,hy'⟩ := hp x
      exact ⟨y,hy,by rw [iterateFrobenius_def, pow_succ, pow_mul, hy', map_pow]⟩
    exact hb F hs he

theorem generators {p : ℕ} [Fact p.Prime] [Algebra.IsAlgebraic K E] [IsAlgClosed E] [CharP K p] [CharP E p]
    (b : List K) (hb : Generates p b) (s : Set E) (hs : s.Finite) :
    ∃ l : List E, l.length ≤ b.length+1 ∧ s ⊆ (adjoin K {x | x ∈ l} : Set E) := by
  obtain ⟨e,z,hz⟩ := powered (K := K) p s hs
  choose r hr using fun a : E => IsAlgClosed.exists_pow_nat_eq a
    (show 0 < p ^ e from pow_pos (Fact.out : p.Prime).pos _)
  let l := r z :: b.map (fun x => r (algebraMap K E x))
  let L := adjoin K {x | x ∈ l}
  refine ⟨l, by simp [l], ?_⟩
  have he (a : K) (ha : a ∈ b) : ∃ y ∈ L, y ^ p ^ e = algebraMap K E a := by
    refine ⟨_, subset_adjoin K _ (show r (algebraMap K E a) ∈ l from ?_), hr _⟩
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  let G := L.toSubfield.map (iterateFrobenius E p e)
  have hg (x : K) : algebraMap K E x ∈ G := roots b hb L e he x
  have hgz : z ∈ G := by
    refine ⟨r z,?_,hr _⟩
    exact subset_adjoin K _ (show r z ∈ l from List.mem_cons_self)
  have hl (w : E) (hw : w ∈ K⟮z⟯) : w ∈ G := by
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => obtain rfl : w = z := hw; exact hgz
    | algebraMap a => exact hg a
    | add _ _ _ _ ha hc => exact add_mem ha hc
    | mul _ _ _ _ ha hc => exact mul_mem ha hc
    | inv _ _ ha => exact inv_mem ha
  intro x hx
  obtain ⟨y,hy,hy'⟩ := hl _ (hz x hx)
  have hyx : y = x := (iterateFrobenius E p e).injective hy'
  exact hyx ▸ (show y ∈ L from hy)

end TruthMines.SliceBoundary
