module

public import TruthMines.Results.UniformSquarefree.Statement
public import TruthMines.Results.UniformSquarefree.Transfer

/-! # Encoding the varying integral polynomial by bounded natural coordinates -/

@[expose] public section

open Polynomial SquarefreeBoxes
noncomputable section
namespace UniformSquarefree

abbrev Slots (d : ℕ) := Fin (d+1) × Bool

def data {d : ℕ} (f : ℤ[X]) (j : Slots d) : ℕ :=
  let v := f.coeff j.1
  if j.2 then v.toNat else (-v).toNat

lemma data_le {d : ℕ} {f : ℤ[X]} {H : ℝ} (h : Bounded f H) (j : Slots d) :
    (data f j : ℝ) ≤ H := by
  refine le_trans (Nat.cast_le.mpr ?_) (h j.1)
  simp only [data]
  split <;> omega

variable {κ : Type}

lemma lives_over (u : Ultrafilter κ) (d : ℕ) (f : κ → ℤ[X]) :
    let E := Algebra.adjoin ℤ (Set.range (coord u (fun i => data (d := d) (f i))))
    ∃ F : Polynomial E, F.map E.val.toRingHom = (sequence d f).map (up u) := by
  classical
  let z := coord u (fun i => data (d := d) (f i))
  let E := Algebra.adjoin ℤ (Set.range z)
  have hc (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      up u (fun i => ((f i).coeff j : ℚ)) ∈ E := by
    let a : Fin (d+1) := ⟨j,Finset.mem_range.mp hj⟩
    have he : up u (fun i => ((f i).coeff j : ℚ)) = z (a,true) - z (a,false) := by
      change _ = up u (fun i => point (data (f i)) (a,true)) -
        up u (fun i => point (data (f i)) (a,false))
      rw [← map_sub]
      congr 1
      funext i
      simp only [Pi.sub_apply,point,data,a,ite_true,Bool.false_eq_true,ite_false]
      exact_mod_cast (show (f i).coeff j = (((f i).coeff j).toNat : ℤ) -
        ((-((f i).coeff j)).toNat : ℤ) by omega)
    rw [he]
    exact E.sub_mem (Algebra.subset_adjoin (Set.mem_range_self _))
      (Algebra.subset_adjoin (Set.mem_range_self _))
  let b (j : ℕ) : E := if hj : j ∈ Finset.range (d+1) then ⟨_,hc j hj⟩ else 0
  refine ⟨∑ j ∈ Finset.range (d+1), C (b j) * X^j, ?_⟩
  simp only [sequence, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,b,dite_eq_left hj]
  rfl

end UniformSquarefree
