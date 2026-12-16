import TruthMines.AlternatingRank.Operator

/-! The two uncontracted slots of the extended difference tensor. -/

open Matrix

namespace TruthMines.AlternatingRank

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def gram (f : Bits ι → R) (l : List (ι → R)) : Matrix ι ι R :=
  Matrix.of fun i j => applyList l (deriv (Pi.single i 1) (deriv (Pi.single j 1) f)) 0

theorem gram_add (f : Bits ι → R) (l : List (ι → R)) (u v : ι → R) :
    gram f ((u+v)::l) = gram f (u::l) + gram f (v::l) := by
  ext i j
  simp [gram, applyList, deriv_add]

theorem gram_smul (f : Bits ι → R) (l : List (ι → R)) (t : R) (u : ι → R) :
    gram f ((t • u)::l) = t • gram f (u::l) := by
  ext i j
  simp [gram, applyList, deriv_smul]

theorem gram_perm (f : Bits ι → R) {l l' : List (ι → R)} (h : List.Perm l l') :
    gram f l = gram f l' := by
  ext i j
  simp only [gram, of_apply, apply_perm h]

theorem gram_symm (f : Bits ι → R) (l : List (ι → R)) : (gram f l)ᵀ = gram f l := by
  ext i j
  simp only [gram, transpose_apply, of_apply]
  rw [deriv_comm]

theorem gram_map {S : Type*} [CommRing S] (φ : R →+* S)
    (f : Bits ι → R) (l : List (ι → R)) :
    (gram f l).map φ = gram (φ ∘ f) (l.map (fun v => φ ∘ v)) := by
  ext i j
  simp only [gram, Matrix.map_apply, of_apply, deriv_list, deriv_single, map_add, apply_map]

theorem gram_mulVec (f : Bits ι → R) (l : List (ι → R)) (w : ι → R) (i : ι) :
    (gram f l *ᵥ w) i = deriv (Pi.single i 1) (deriv w (applyList l f)) 0 := by
  rw [deriv_comm, deriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gram, of_apply, deriv_list]
  rw [mul_comm, deriv_comm (Pi.single i (1:R)), deriv_single]

theorem gram_pair (f : Bits ι → R) (l : List (ι → R)) (v w : ι → R) :
    v ⬝ᵥ gram f l *ᵥ w = applyList (v::w::l) f 0 := by
  rw [applyList, applyList, deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gram_mulVec, deriv_single]

theorem gram_rotate (f : Bits ι → R) (l : List (ι → R)) (a v w : ι → R) :
    v ⬝ᵥ gram f (a::l) *ᵥ w = a ⬝ᵥ gram f (v::l) *ᵥ w := by
  rw [gram_pair, gram_pair]
  simp only [applyList]
  rw [deriv_comm w a, deriv_comm v a, deriv_comm w v]

end TruthMines.AlternatingRank
