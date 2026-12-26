module

public import TruthMines.Results.SparseFractions.Quadratic

/-!
# Conjugate pairs in the quadratic order

Work with pairs of integer polynomials in the two roots. We only need
the integrality of their trace and norm.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.SparseFractions

variable {a : ℤ} {K : Type} [Field K] {r : Root a K} {x y u v : K}

def Conj (r : Root a K) (x y : K) :=
  ∃ p q : ℤ, x = p + q * r.θ ∧ y = p - q * r.leading

namespace Conj

theorem int (r : Root a K) (m : ℤ) : Conj r m m :=
  ⟨m,0,by simp⟩

theorem theta (r : Root a K) : Conj r r.θ (-r.leading) :=
  ⟨0,1,by simp⟩

theorem symm (h : Conj r x y) : Conj r y x := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  refine ⟨p-a*q,-q,?_⟩
  simp only [Root.leading,Int.cast_sub,Int.cast_mul,Int.cast_neg]
  constructor <;> ring

theorem add (h : Conj r x y) (g : Conj r u v) : Conj r (x+u) (y+v) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  obtain ⟨m,n,rfl,rfl⟩ := g
  refine ⟨p+m,q+n,?_⟩
  simp only [Int.cast_add]
  constructor <;> ring

theorem neg (h : Conj r x y) : Conj r (-x) (-y) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  refine ⟨-p,-q,?_⟩
  simp only [Int.cast_neg]
  constructor <;> ring

theorem mul (h : Conj r x y) (g : Conj r u v) : Conj r (x*u) (y*v) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  obtain ⟨m,n,rfl,rfl⟩ := g
  refine ⟨p*m+q*n,p*n+q*m-a*q*n,?_⟩
  simp only [Root.leading,Int.cast_add,Int.cast_sub,Int.cast_mul]
  constructor <;> linear_combination (q : K) * n * r.eqn

theorem trace (h : Conj r x y) : ∃ t : ℤ, x+y = t := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  refine ⟨p+p-a*q,?_⟩
  simp only [Root.leading,Int.cast_add,Int.cast_sub,Int.cast_mul]
  ring

theorem norm (h : Conj r x y) : ∃ t : ℤ, x*y = t := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  refine ⟨p*p-a*p*q-q*q,?_⟩
  simp only [Root.leading,Int.cast_sub,Int.cast_mul]
  linear_combination -(q : K)^2 * r.eqn

end Conj

end TruthMines.GeometricFractions
