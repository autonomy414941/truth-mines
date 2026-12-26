module

public import TruthMines.Results.ParityPolicy.Search

/-!
Maintain a word witnessing nonvanishing. If a coordinate pencil
cannot raise the rank, the next letter of this word gives a direction
of motion preserving all the kernel constraints.
-/

@[expose] public section

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_step (f : Bits ι → Bit) (a u : Vec ι) (l : Word ι) (t : Poly) :
    matrix f ((a + t • u)::l) = matrix f (a::l) + t • matrix f (u::l) := by
  rw [matrix,gram_add,gram_smul]; rfl

theorem score_step (f : Bits ι → Bit) (a u : Vec ι) (l : Word ι) (t : Poly) :
    score f ((a + t • u)::l) =
      ((matrix f (a::l)).map up + up t • (matrix f (u::l)).map up).rank := by
  unfold score
  rw [matrix_step]
  congr 1
  ext i j
  simp

theorem score_perm (f : Bits ι → Bit) {l r : Word ι} (h : List.Perm l r) :
    score f l = score f r := by
  unfold score matrix
  rw [gram_perm _ h]

theorem active_perm (f : Bits ι → Bit) {l r : Word ι} (h : List.Perm l r) :
    active f l ↔ active f r := by
  unfold active
  rw [apply_perm h]

theorem matrix_perm (f : Bits ι → Bit) {l r : Word ι} (h : List.Perm l r) :
    matrix f l = matrix f r := gram_perm _ h

omit [DecidableEq ι] in
theorem up_mul (M : Matrix ι ι Poly) (w : Vec ι) :
    up ∘ (M *ᵥ w) = M.map up *ᵥ (up ∘ w) := by
  funext i
  exact up.map_mulVec _ _ _

omit [DecidableEq ι] in
theorem up_ker {M : Matrix ι ι Poly} {w : Vec ι} (h : M *ᵥ w = 0) :
    M.map up *ᵥ (up ∘ w) = 0 := by
  rw [← up_mul, h]
  funext
  exact up.map_zero

theorem grid_change {f : Bits ι → Bit} {a : Vec ι} {l : Word ι}
    (h : ∀ i : ι, ∀ t ∈ grid (Fintype.card ι),
      score f ((a + t • Pi.single i 1)::l) ≤ score f (a::l))
    {u w : Vec ι} (hu : matrix f (a::l) *ᵥ u = 0) (hw : matrix f (a::l) *ᵥ w = 0) :
    matrix f (u::l) *ᵥ w = 0 := by
  funext i
  let v : Vec ι := Pi.single i 1
  have he : u ⬝ᵥ (matrix f (v::l) *ᵥ w) = 0 := by
    apply up_injective
    rw [up.map_zero, up.map_dotProduct, up_mul]
    obtain ⟨z,hz⟩ := grid_tangent (matrix f (a::l) |>.map up)
      (matrix f (v::l) |>.map up) (fun t ht => by rw [← score_step]; exact h i t ht)
      _ (up_ker hw)
    have hs : ((matrix f (a::l)).map up)ᵀ = (matrix f (a::l)).map up := by
      rw [← Matrix.transpose_map, matrix, gram_symm]
    rw [← hz, mulVecLin_apply, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hs, up_ker hu, zero_dotProduct]
  unfold matrix at *
  rw [gram_rotate, show v = Pi.single i 1 from rfl, single_dotProduct, one_mul] at he
  exact he

theorem grid_move {f : Bits ι → Bit} {u : Vec ι} {us : Word ι}
    (ha : active f (u::us)) (a : Vec ι) (l : Word ι) :
    ∃ t ∈ grid (Fintype.card ι), score f (a::l) ≤ score f ((a + t • u)::l) ∧
      active f ((a + t • u)::us) := by
  let z (x : Vec ι) := applyList (x::us) (C ∘ f) 0
  have hn : up (z u) ≠ 0 := fun h => ha (up_injective (h.trans up.map_zero.symm))
  obtain ⟨t,ht,hb,hr⟩ := grid_pivot ((matrix f (a::l)).map up)
    ((matrix f (u::l)).map up) 0 (-(up (z a)) / up (z u))
  rw [zero_smul,add_zero] at hr
  refine ⟨t,ht,by rw [score_step]; exact hr, ?_⟩
  intro h
  have hv : z a + t * z u = 0 := by
    change applyList _ _ _ = 0 at h
    rw [applyList,deriv_add,deriv_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  apply hb
  rw [eq_div_iff hn]
  exact eq_neg_of_add_eq_zero_right (by rw [← map_mul, ← map_add, hv, map_zero])

end

end TruthMines.ParityPolicy
