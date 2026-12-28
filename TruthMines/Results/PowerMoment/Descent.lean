module

public import TruthMines.Results.PowerMoment.Selection

/-! # The two rank alternatives descend to the generated field -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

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

lemma Sample.common {ℓ K j : ℕ} {r : Run ℓ K j} (x a : Sample r) :
    (∑ k, x.val k ^ ℓ) = ∑ k, a.val k ^ ℓ := by
  simp only [Sample.val, ← map_pow, ← map_sum]
  congr 1
  funext t
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact_mod_cast (show ∑ k, x.pt t k ^ ℓ = ∑ k, a.pt t k ^ ℓ from
    (x.rep t).eq.trans (a.rep t).eq.symm)

variable {ℓ : ℕ}

def shared (ℓ : ℕ) (x : Fin m → J → E) (a : J → E) :=
  0 < ℓ ∧ ∀ i, (∑ k, x i k ^ ℓ) = ∑ k, a k ^ ℓ

lemma shared.descend (f : E →ₐ[ℚ] E') (h : shared ℓ (fun i => f ∘ x i) (f ∘ a)) :
    shared ℓ x a := by
  refine ⟨h.1,fun i => ?_⟩
  apply f.injective
  simp only [map_sum,map_pow]
  exact h.2 i

lemma shared.diff (h : shared ℓ x a) (i : Fin m) :
    (∑ k, x i k ^(ℓ - 1) • D ℚ E (x i k)) = ∑ k, a k ^(ℓ - 1) • D ℚ E (a k) := by
  have he := congrArg (D ℚ E) (h.2 i)
  simp only [map_sum,Derivation.leibniz_pow, ← Finset.smul_sum] at he
  apply (smul_right_injective (M := Ω[E⁄ℚ]) (show (ℓ : E) ≠ 0 by exact_mod_cast h.1.ne'))
  simpa only [Nat.cast_smul_eq_nsmul]
    using he

end PowerMoment
