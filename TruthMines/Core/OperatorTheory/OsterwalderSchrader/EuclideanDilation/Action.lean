module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Kernel
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Unitary

/-!
# Time translations and reflection on the Euclidean Hilbert space

The kernel vectors are a total family. Their Gram matrix depends on
distance alone, so every isometry of the real line induces a unitary.
No continuity in operator norm is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open HermitianFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Ambient (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] :=
  RKHS.OfKernel (kernel C)

namespace Ambient

variable {C : ℝ≥0 → H →L[ℂ] H} [Fact (kernel C).PosSemidef]

/-- The copy of H at each real time. -/
abbrev atTime (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] (s : ℝ) :
    H →L[ℂ] Ambient C :=
  RKHS.kerFun (Ambient C) s

theorem value (s t : ℝ) (x : H) :
    (atTime C t x) s = C (nndist s t) x := by
  rw [atTime, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  rfl

theorem gram (s t : ℝ) (x y : H) :
    inner ℂ (atTime C s x) (atTime C t y) = inner ℂ x (C (nndist s t) y) := by
  rw [atTime, RKHS.kerFun_inner, value]

theorem total (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] :
    Total fun p : ℝ × H => atTime C p.1 p.2 := by
  rw [Total, show Set.range (fun p : ℝ × H => atTime C p.1 p.2) =
      {RKHS.kerFun (Ambient C) x v | (x) (v)} by
    ext a
    exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨x, v, h⟩ => ⟨(x,v), h⟩⟩]
  exact RKHS.kerFun_dense _

theorem reindex (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef]
    (f : ℝ → ℝ) (hs : Function.Surjective f)
    (hd : ∀ s t, nndist (f s) (f t) = nndist s t) :
    ∃ U : Ambient C ≃ₗᵢ[ℂ] Ambient C, ∀ s x, U (atTime C s x) = atTime C (f s) x := by
  let w := fun p : ℝ × H => atTime C (f p.1) p.2
  have hw : Total w := by
    have he : Set.range w = Set.range (fun p : ℝ × H => atTime C p.1 p.2) := by
      ext v
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(f p.1, p.2), rfl⟩
      · rintro ⟨⟨t, x⟩, rfl⟩
        obtain ⟨s, rfl⟩ := hs t
        exact ⟨(s, x), rfl⟩
    rw [Total, he]
    exact total C
  obtain ⟨U, hU⟩ := (total C).unitary hw (by
    intro p q
    simp only [w, gram, hd])
  exact ⟨U, fun s x => hU (s,x)⟩

theorem hasTranslate (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] (a : ℝ) :
    ∃ U : Ambient C ≃ₗᵢ[ℂ] Ambient C, ∀ s x, U (atTime C s x) = atTime C (a+s) x :=
  reindex C (a + ·) (fun t => ⟨t-a, by dsimp; abel⟩) (nndist_add_left a)

theorem hasReverse (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] :
    ∃ U : Ambient C ≃ₗᵢ[ℂ] Ambient C, ∀ s x, U (atTime C s x) = atTime C (-s) x :=
  reindex C Neg.neg (fun t => ⟨-t, neg_neg _⟩) nndist_neg_neg

def translate (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] (a : ℝ) :=
  (hasTranslate C a).choose

def reverse (C : ℝ≥0 → H →L[ℂ] H) [Fact (kernel C).PosSemidef] :=
  (hasReverse C).choose

theorem translate_atTime (a s : ℝ) (x : H) :
    translate C a (atTime C s x) = atTime C (a+s) x :=
  (hasTranslate C a).choose_spec s x

theorem reverse_atTime (s : ℝ) (x : H) :
    reverse C (atTime C s x) = atTime C (-s) x :=
  (hasReverse C).choose_spec s x

theorem reverse_value (f : Ambient C) (s : ℝ) : (reverse C f) s = f (-s) := by
  apply ext_inner_left ℂ
  intro x
  rw [← RKHS.kerFun_inner, ← RKHS.kerFun_inner]
  change inner ℂ (atTime C s x) (reverse C f) = inner ℂ (atTime C (-s) x) f
  simpa only [reverse_atTime, neg_neg] using
    (reverse C).inner_map_map (atTime C (-s) x) f

theorem translate_value (a : ℝ) (f : Ambient C) (s : ℝ) :
    translate C a f s = f (s-a) := by
  apply ext_inner_left ℂ
  intro x
  rw [← RKHS.kerFun_inner, ← RKHS.kerFun_inner]
  change inner ℂ (atTime C s x) (translate C a f) = inner ℂ (atTime C (s-a) x) f
  simpa only [translate_atTime, show a + (s-a) = s by abel] using
    (translate C a).inner_map_map (atTime C (s-a) x) f

end Ambient

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
