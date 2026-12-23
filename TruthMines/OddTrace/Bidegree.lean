module

public import TruthMines.OddTrace.Closures
public import TruthMines.OddTrace.KernelDegree

/-!
# Bidegree of the prime cycle on the product

The residue degrees here are those of the morphisms of affine
schemes at the generic point of the graph. We compute them in a
common field using the two coordinate rings.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open AlgebraicGeometry CategoryTheory Polynomial IntermediateField Branch
open scoped Classical

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

abbrev surface (P : k[X]) (σ : k) := Spec (CommRingCat.of (CoordinateRing P σ))

def fst (P : k[X]) (σ τ : k) : product P σ τ ⟶ surface P σ :=
  Spec.map (CommRingCat.ofHom (left P σ τ).toRingHom)

def snd (P : k[X]) (σ τ : k) : product P σ τ ⟶ surface P τ :=
  Spec.map (CommRingCat.ofHom (right P σ τ).toRingHom)

variable {P : k[X]} {σ τ : k} {t : L}
  (a : Point P σ (AdjoinSimple.gen k t) L) (b : Point P τ (AdjoinSimple.gen k t) L)

theorem fst_degree :
    (fst P σ τ).residueDegree (genericPoint a b) = Branch.degree k⟮t⟯ a b := by
  have he : ((pair a b).comp (left P σ τ)) = value a := AlgHom.ext (pair_left a b)
  unfold fst genericPoint prime Branch.degree
  have h₂ := AffineDegree.of_algebra (A := CoordinateRing P σ) (B := ProductRing P σ τ)
    (k := k) (L := L) (left P σ τ) (pair a b) (sheet k⟮t⟯ a)
    ((sheet k⟮t⟯ a)⟮b.x,b.y⟯)
  unfold AffineDegree.point at h₂
  apply h₂
  · rw [he, surface_closure, range_base]
  · exact closure_left a b

theorem snd_degree :
    (snd P σ τ).residueDegree (genericPoint a b) = Branch.degree k⟮t⟯ b a := by
  have he : ((pair a b).comp (right P σ τ)) = value b := AlgHom.ext (pair_right a b)
  unfold snd genericPoint prime Branch.degree
  have h₂ := AffineDegree.of_algebra (A := CoordinateRing P τ) (B := ProductRing P σ τ)
    (k := k) (L := L) (right P σ τ) (pair a b) (sheet k⟮t⟯ b)
    ((sheet k⟮t⟯ b)⟮a.x,a.y⟯)
  unfold AffineDegree.point at h₂
  apply h₂
  · rw [he, surface_closure, range_base]
  · exact closure_right a b

theorem both [CharZero k] [CharZero L]
    (hs : σ^2 = 1) (ht : τ^2 = 1) (hu : Transcendental k t)
    (hg : (aeval (AdjoinSimple.gen k t) P)^2 ≠ 4)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 5) {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i)
    (h : Incident ((algebraMap k L ζ)^i) a b) (hx : Transcendental k⟮t⟯ a.x) :
    ((fst P σ τ) (genericPoint a b)).asIdeal = ⊥ ∧
    ((snd P σ τ) (genericPoint a b)).asIdeal = ⊥ ∧
    (fst P σ τ).residueDegree (genericPoint a b) = 2 ∧
    (snd P σ τ).residueDegree (genericPoint a b) = 2 ∧
    AlgebraicCycle.degree (fst P σ τ) (cycle a b) = 2 ∧
    AlgebraicCycle.degree (snd P σ τ) (cycle a b) = 2 := by
  have ht' : Transcendental k (AdjoinSimple.gen k t) := by
    rw [← transcendental_algebraMap_iff (algebraMap k⟮t⟯ L).injective,
      AdjoinSimple.algebraMap_gen]
    exact hu
  have hζ' := hζ.map_of_injective (algebraMap k k⟮t⟯).injective
  have hi' : Incident ((algebraMap k⟮t⟯ L (algebraMap k k⟮t⟯ ζ))^i) a b := by
    exact h
  obtain ⟨hy,_,_,d,e⟩ := bidegree (mapped_square hs) (mapped_square ht) hg hζ' hi hi' hx
  refine ⟨first a b ht' hs hg hx,second a b ht' ht hg hy,?_⟩
  simp only [cycle,AlgebraicCycle.degree_single,fst_degree,snd_degree,d,e]
  norm_num

end Graph

end Twist

end

end TruthMines.OddTrace
