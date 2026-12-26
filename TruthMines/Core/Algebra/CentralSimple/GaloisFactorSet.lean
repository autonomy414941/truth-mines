/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.GaloisHomogeneousBasis

/-!
# Factor sets of full-degree Galois-field embeddings

Skolem–Noether supplies implementing units for every automorphism of
an embedded full-degree finite Galois field. Their multiplicative
defect belongs to the embedded field by the actual self-centralizer
theorem. Associativity gives the native second cocycle identity.
-/

@[expose] public noncomputable section

open scoped BigOperators
open CategoryTheory groupCohomology Module
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K L A : Type u} [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A]
  [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]

variable (j : L →ₐ[K] A)

/-- A full-degree embedded finite Galois field admits implementing
units and their actual native factor set. No normalization is needed. -/
theorem exists_galois_factorSet (hd : Module.finrank K A = Module.finrank K L ^ 2) :
    ∃ (w : Gal(L/K) → Aˣ) (z : FactorSet K L),
      (∀ g a, (w g : A) * j a = j (g a) * (w g : A)) ∧
      (∀ g h, (w g : A) * (w h : A) = j (factor z g h) * (w (g*h) : A)) := by
  classical
  have hw (g : Gal(L/K)) : ∃ w : Aˣ, ∀ a : L, j (g a) = (w : A) * j a * (w⁻¹ : Aˣ).val :=
    skolemNoether j (j.comp g.toAlgHom)
  choose w hw using hw
  have ht (g : Gal(L/K)) (a : L) : (w g : A)*j a = j (g a)*(w g : A) := by
    rw [hw,mul_assoc,Units.inv_mul,mul_one]
  let B := j.range
  let eB : L ≃ₐ[K] B := AlgEquiv.ofInjective j j.injective
  let : IsSimpleRing B := IsSimpleRing.of_ringEquiv eB.toRingEquiv inferInstance
  let : IsMulCommutative B := IsMulCommutative.of_comm fun a b => by
    obtain ⟨a,rfl⟩ := eB.surjective a
    obtain ⟨b,rfl⟩ := eB.surjective b
    rw [← map_mul,← map_mul,mul_comm a b]
  have hc : Subalgebra.centralizer K (B : Set A) = B :=
    (square_finrank_iff_selfCentralizer B).1 (by rw [← eB.toLinearEquiv.finrank_eq]; exact hd)
  let v (g h : Gal(L/K)) : Aˣ := w g*w h*(w (g*h))⁻¹
  have hv (g h : Gal(L/K)) : ∃ c : L, c ≠ 0 ∧ j c = (v g h : A) := by
    have hcent : (v g h : A) ∈ Subalgebra.centralizer K (B : Set A) := by
      apply (Subalgebra.mem_centralizer_iff K).mpr
      rintro _ ⟨a,rfl⟩
      let s := g*h
      let b := s⁻¹ a
      have hab : s b = a := s.apply_symm_apply a
      have hi : ((w s)⁻¹ : Aˣ).val * j (s b) = j b * ((w s)⁻¹ : Aˣ).val := by
        rw [hw,mul_assoc] -- left inverse cancellation
        simp
      change j a * ((w g : A)*(w h : A)*((w s)⁻¹ : Aˣ).val) =
        ((w g : A)*(w h : A)*((w s)⁻¹ : Aˣ).val) * j a
      rw [← hab]
      symm
      calc
        ((w g : A)*(w h : A)*((w s)⁻¹ : Aˣ).val) * j (s b) =
            ((w g : A)*(w h : A)) * (((w s)⁻¹ : Aˣ).val * j (s b)) := by simp [mul_assoc]
        _ = (w g : A) * ((w h : A)*j b) * ((w s)⁻¹ : Aˣ).val := by rw [hi]; simp [mul_assoc]
        _ = j (s b) * ((w g : A)*(w h : A)*((w s)⁻¹ : Aˣ).val) := by
          rw [ht h b,← mul_assoc ((w g : A)) (j (h b)),ht g (h b)]
          change (j (s b) * (w g : A) * (w h : A)) * ((w s)⁻¹ : Aˣ).val = _
          simp [mul_assoc]
    rw [hc] at hcent
    obtain ⟨c,hc⟩ := hcent
    exact ⟨c,fun hz => Units.ne_zero (v g h) (by rw [← hc,hz,map_zero]),hc⟩
  choose c hne he using hv
  let a (g h : Gal(L/K)) : Lˣ := Units.mk0 (c g h) (hne g h)
  have hp (g h : Gal(L/K)) : (w g : A)*(w h : A) = j (a g h : L)*(w (g*h) : A) := by
    change _ = j (c g h)*_
    rw [he]
    simp [v,mul_assoc]
  let f : Gal(L/K) × Gal(L/K) → factorRep K L := fun p => (Additive.ofMul (a p.1 p.2) : Additive Lˣ)
  have hf : f ∈ cocycles₂ (factorRep K L) := by
    apply (mem_cocycles₂_iff f).2
    intro g h k
    change Additive.ofMul (a (g*h) k * a g h) = Additive.ofMul ((g • a h k) * a g (h*k))
    apply congrArg Additive.ofMul
    apply Units.ext
    apply j.injective
    change j ((a (g*h) k : L)*(a g h : L)) = j (g (a h k : L)*(a g (h*k) : L))
    have hh : j (a g h : L)*j (a (g*h) k : L)*(w ((g*h)*k) : A) =
        j (g (a h k : L))*j (a g (h*k) : L)*(w ((g*h)*k) : A) := by
      calc
        j (a g h : L)*j (a (g*h) k : L)*(w ((g*h)*k) : A) =
            j (a g h : L)*(j (a (g*h) k : L)*(w ((g*h)*k) : A)) := by rw [mul_assoc]
        _ = ((w g : A)*(w h : A))*(w k : A) := by rw [← hp (g*h) k,← mul_assoc,← hp g h]
        _ = (w g : A)*(j (a h k : L)*(w (h*k) : A)) :=
          (mul_assoc _ _ _).trans (congrArg (fun x : A => (w g : A)*x) (hp h k))
        _ = j (g (a h k : L))*(j (a g (h*k) : L)*(w (g*(h*k)) : A)) := by
          rw [← mul_assoc,ht,mul_assoc,hp g (h*k)]
        _ = _ := by rw [← mul_assoc,← mul_assoc g h k]
    have hcancel := congrArg (fun x : A => x * ((w ((g*h)*k))⁻¹ : Aˣ).val) hh
    have hJ : j (a g h : L)*j (a (g*h) k : L) = j (g (a h k : L))*j (a g (h*k) : L) := by
      simpa [mul_assoc] using hcancel
    rw [mul_comm (a (g*h) k : L),map_mul,map_mul,hJ]
  exact ⟨w,⟨f,hf⟩,ht,hp⟩

end TruthMines.Core.Algebra.CentralSimple
