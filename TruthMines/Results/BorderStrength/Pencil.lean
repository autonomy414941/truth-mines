module

public import TruthMines.Results.BorderStrength.Closure

/-!
The four-term degeneration of Ballico, Bik, Oneto and Ventura, applied
simultaneously to all blocks with the same parameter and auxiliary variables.
-/

@[expose] public section

open Finset MvPolynomial TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {V K : Type} [Field K]

theorem pencil (x y u v f g p q : MvPolynomial V K)
    (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1) (hu : u.IsHomogeneous 1)
    (hv : v.IsHomogeneous 1) (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous 2)
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2) (t : K) (ht : t ≠ 0) :
    ∃ L R : Fin 3 → MvPolynomial V K, (∀ i, (L i).IsHomogeneous 2 ∧ (R i).IsHomogeneous 2) ∧
      x*x*f + y*y*g + u*u*p + v*v*q + C t * (g*f - q*p) = ∑ i, L i * R i := by
  let a := ![x*x + C t * g, -(u*u - C t * q), -(x*y - u*v)]
  let b := ![y*y + C t * f, v*v - C t * p, x*y + u*v]
  refine ⟨fun i => C t⁻¹ * a i,b,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨((hx.mul hx).add (hg.C_mul _)).C_mul _,(hy.mul hy).add (hf.C_mul _)⟩
    · exact ⟨((hu.mul hu).sub (hq.C_mul _)).neg.C_mul _,(hv.mul hv).sub (hp.C_mul _)⟩
    · exact ⟨((hx.mul hy).sub (hu.mul hv)).neg.C_mul _,(hx.mul hy).add (hu.mul hv)⟩
  have he : C t * C t⁻¹ = (1 : MvPolynomial V K) := by
    rw [← map_mul,mul_inv_cancel₀ ht,map_one]
  have hn : (C t : MvPolynomial V K) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact zero_ne_one he
  apply mul_left_cancel₀ hn
  rw [mul_sum]
  have hh (i : Fin 3) : C t * (C t⁻¹ * a i * b i) = a i * b i := by
    rw [← mul_assoc,← mul_assoc,he,one_mul]
  simp only [hh,Fin.sum_univ_three]
  change _ = (x*x + C t*g) * (y*y + C t*f) +
    (-(u*u - C t*q)) * (v*v - C t*p) + (-(x*y - u*v)) * (x*y + u*v)
  ring

variable {I J : Type} [Fintype I] [Fintype J]

def direction (w : I × Fin 4 → J → K) : Form (I × Fin 4) J K :=
  ∑ i, (aux w (i,1) * aux w (i,0) - aux w (i,3) * aux w (i,2))

theorem punctured (w : I × Fin 4 → J → K) (t : K) (ht : t ≠ 0) :
    Splits (quartic w + C t * direction w) (3 * Fintype.card I) := by
  let x (i : I) (j : Fin 4) : Form (I × Fin 4) J K := X (Sum.inl (i,j))
  choose L R h h' using fun i => pencil (x i 0) (x i 1) (x i 2) (x i 3)
    (aux w (i,0)) (aux w (i,1)) (aux w (i,2)) (aux w (i,3))
    (isHomogeneous_X _ _) (isHomogeneous_X _ _) (isHomogeneous_X _ _) (isHomogeneous_X _ _)
    (aux_two _ _) (aux_two _ _) (aux_two _ _) (aux_two _ _) t ht
  have he : 3 * Fintype.card I = Fintype.card (I × Fin 3) := by simp [mul_comm]
  have hf : quartic w + C t * direction w = ∑ z : I × Fin 3, L z.1 z.2 * R z.1 z.2 := by
    rw [quartic,Fintype.sum_prod_type,direction,mul_sum,← sum_add_distrib,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four]
    simpa only [square,x] using h' i
  rw [he,hf]
  exact quadrics (B := I × Fin 3) (fun z => L z.1 z.2) (fun z => R z.1 z.2) (fun z => h z.1 z.2)

theorem border [Infinite K] (w : I × Fin 4 → J → K) :
    BorderAtMost (quartic w) (3 * Fintype.card I) :=
  border_of_line _ _ (punctured w)

end
end TruthMines.Results.BorderStrength
