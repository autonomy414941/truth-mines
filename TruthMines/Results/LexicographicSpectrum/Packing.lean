module

public import TruthMines.Results.LexicographicSpectrum.Images
public import TruthMines.Results.LexicographicSpectrum.Words
public import TruthMines.Results.LexicographicSpectrum.Fourier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

/-!
# Orthogonal packing bound for a graph homomorphism

Each joined source copy has a large image, hence a large independent
family of vectors. Different copies have mutually orthogonal spans.
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.LexicographicSpectrum

open Finset
open scoped ComplexOrder

variable {E Y : Type} [Fintype E]

theorem orthogonal_sum {A : Type} [Fintype A] {B : A → Type} [∀ i, Fintype (B i)]
    (v : (i : A) → B i → E → ℂ) (ind : ∀ i, LinearIndependent ℂ (v i))
    (cross : ∀ i j, i ≠ j → ∀ u w, star (v i u) ⬝ᵥ v j w = 0) :
    LinearIndependent ℂ (fun a : Sigma B => v a.1 a.2) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  let z := fun i => ∑ u, c ⟨i,u⟩ • v i u
  rw [Fintype.sum_sigma] at hc
  change ∑ i, z i = 0 at hc
  rintro ⟨i,u⟩
  refine Fintype.linearIndependent_iff.mp (ind i) (fun u => c ⟨i,u⟩) ?_ u
  suffices z i = 0 from this
  apply dotProduct_star_self_eq_zero.mp
  have eq : star (z i) ⬝ᵥ (∑ j, z j) = 0 := by rw [hc, dotProduct_zero]
  rw [dotProduct_sum, Fintype.sum_eq_single i] at eq
  · exact eq
  intro j hj
  unfold z
  rw [star_sum, sum_dotProduct]
  refine sum_eq_zero fun x _ => ?_
  rw [star_smul, smul_dotProduct, dotProduct_sum]
  simp [dotProduct_smul, cross i j hj.symm]

theorem packing {a k : ℕ} (v : Y → E → ℂ) (hv : Wide v)
    (w : Fin a → (Fin k → Fin 18) → Y)
    (local_ne : ∀ i x y, (base.power k).D.Adj x y → w i x ≠ w i y)
    (cross : ∀ i j, i ≠ j → ∀ x y, star (v (w i x)) ⬝ᵥ v (w j y) = 0) :
    (a : ℝ) * ((18 / 4 : ℝ) ^ exponent) ^ k ≤ Fintype.card E := by
  let s := fun i => univ.image (w i)
  choose I inst g many ind using fun i => hv ↥(s i) Subtype.val Subtype.val_injective
  let u := fun i j => v (g i j).val
  have sep (i j : Fin a) (ne : i ≠ j) (x : I i) (y : I j) :
      star (u i x) ⬝ᵥ u j y = 0 := by
    obtain ⟨r, _, er⟩ := mem_image.mp (g i x).property
    obtain ⟨t, _, et⟩ := mem_image.mp (g j y).property
    simpa only [er, et] using cross i j ne r t
  have total := (orthogonal_sum u ind sep).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sigma] at total
  have bound (i : Fin a) : ((18 / 4 : ℝ) ^ exponent) ^ k ≤ Fintype.card (I i) := by
    have r := many i
    rw [Fintype.card_coe] at r
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm exponent,
      Real.rpow_natCast_mul (by norm_num)]
    exact (Real.rpow_le_rpow (by positivity) (many_images _ (local_ne i)) exponent_pos.le).trans r
  calc (a : ℝ) * ((18 / 4 : ℝ) ^ exponent) ^ k
      = ∑ _ : Fin a, ((18 / 4 : ℝ) ^ exponent) ^ k := by simp
    _ ≤ ∑ i : Fin a, (Fintype.card (I i) : ℝ) := sum_le_sum fun i _ => bound i
    _ ≤ _ := by exact_mod_cast total

theorem obstruction {a b k d : ℕ} (hd : 512 ^ 16 ≤ d)
    (h : ((Graph.clique a).prod (base.power k)).Maps
      ((Graph.clique b).prod ((blown d).power k))) :
    (a : ℝ) * ((18 / 4 : ℝ) ^ exponent) ^ k ≤ b * (4 * (d : ℝ)) ^ k := by
  obtain ⟨f, hf⟩ := h
  let v := blocks (vector (d := d)) k b
  have wide : Wide v := wide_blocks _ d hd (by simp [Letter]) vector_independent k b
  have c : Fintype.card (Fin b × (Fin k → Axis d)) = b * (4 * d) ^ k := by
    simp [Axis]
  refine (packing (a := a) (k := k) v wide (fun i x => f (i,x)) ?_ ?_).trans_eq ?_
  · intro i x y e
    exact (hf (x := (i,x)) (y := (i,y)) (.inr e)).ne
  · intro i j ne x y
    apply blocks_orth
    rcases hf (x := (i,x)) (y := (j,y)) (.inl ne) with h | ⟨t,ht⟩
    · exact .inl h
    · exact .inr ⟨t, vector_orth _ _ ht⟩
  · exact_mod_cast c

end TruthMines.Results.LexicographicSpectrum
