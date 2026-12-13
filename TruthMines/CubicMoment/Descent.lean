import TruthMines.CubicMoment.Selection

/-! # The two rank alternatives descend to the generated field -/

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith CubicSurfaces Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicMoment

variable {E E' β : Type} [Field E] [CharZero E] [Field E'] [CharZero E']
  {m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

lemma Frame.descend (f : E →ₐ[ℚ] E')
    (h : Frame d (f ∘ b) (fun i => f ∘ x i) (f ∘ a)) : Frame d b x a := by
  have hf : Free (columns d b x) := by
    rw [← free_map f]
    convert h.free using 1
    funext j
    cases j <;> rfl
  have hh (k) := (space_map f hf.left (a k)).mp (h.anchor k)
  have he (hd : d = 1) (i k) : D ℚ E (x i k) ∉ space b :=
    fun e => h.fresh hd i k ((space_map f hf.left (x i k)).mpr e)
  refine ⟨h.dim,hf,hh,he,fun hd i => ?_⟩
  have h0 := free_extend.mpr ⟨hf.left,he hd i 0⟩
  rw [← space_map f h0]
  have h' : f ∘ extend b (x i 0) = extend (f ∘ b) (f (x i 0)) := by
    funext j
    cases j <;> rfl
  rw [h']
  exact h.dep hd i

lemma Sample.cubes {K j : ℕ} {r : Run K j} (x a : Sample r) :
    (∑ k, x.val k ^ 3) = ∑ k, a.val k ^ 3 := by
  simp only [Sample.val, ← map_pow, ← map_sum]
  congr 1
  funext t
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact_mod_cast (show ∑ k, x.pt t k ^ 3 = ∑ k, a.pt t k ^ 3 from
    (x.rep t).eq.trans (a.rep t).eq.symm)

def shared (x : Fin m → J → E) (a : J → E) :=
  ∀ i, (∑ k, x i k ^ 3) = ∑ k, a k ^ 3

lemma shared.descend (f : E →ₐ[ℚ] E') (h : shared (fun i => f ∘ x i) (f ∘ a)) :
    shared x a := by
  intro i
  apply f.injective
  simp only [map_sum,map_pow]
  exact h i

lemma shared.diff (h : shared x a) (i : Fin m) :
    (∑ k, x i k ^ 2 • D ℚ E (x i k)) = ∑ k, a k ^ 2 • D ℚ E (a k) := by
  have he := congrArg (D ℚ E) (h i)
  simp only [map_sum,Derivation.leibniz_pow, ← Finset.smul_sum] at he
  apply (smul_right_injective (M := Ω[E⁄ℚ]) (show (3 : E) ≠ 0 by norm_num))
  simpa only [Nat.cast_smul_eq_nsmul, Nat.cast_ofNat, Nat.reduceSub, ofNat_smul_eq_nsmul]
    using he

end CubicMoment
