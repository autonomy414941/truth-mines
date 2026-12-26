module

public import TruthMines.Results.TriangularPacking.Boxes

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

variable {X : Type} {P Q : Region X} {m n : ℕ}

theorem Fits.rotate (h : Fits P m) : Fits (fun x y z => P y z x) m := by
  obtain ⟨I, inst, b, hc, hp, hr⟩ := h
  refine ⟨I, inst, fun i => ⟨(b i).z, (b i).x, (b i).y⟩, hc, ?_,
    fun i a t c => hr i t c a⟩
  intro i j a t c d e f hx hy hz
  obtain ⟨u, v, w, p⟩ := hp i j t c a e f d hy hz hx
  exact ⟨u, p, v, w⟩

theorem Fits.union (h : Fits P m) (k : Fits Q n)
    (hd : ∀ x y z, P x y z → Q x y z → False) :
    Fits (fun x y z => P x y z ∨ Q x y z) (m+n) :=
  h.combine k hd (fun _ _ _ => Or.inl) (fun _ _ _ => Or.inr)

/-- Partition each of three even alphabets into pairs and multiply. -/
theorem bricks {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {f : A × Bool → X} {g : B × Bool → X} {k : C × Bool → X}
    (hf : Function.Injective f) (hg : Function.Injective g) (hk : Function.Injective k)
    (h : ∀ u v w, P (f u) (g v) (k w)) :
    Fits P (Fintype.card A * (Fintype.card B * Fintype.card C)) := by
  refine ⟨A × B × C, inferInstance, fun i =>
    ⟨fun a => f (i.1, a), fun b => g (i.2.1, b), fun c => k (i.2.2, c)⟩,
    by simp, ?_, fun _ _ _ _ => h _ _ _⟩
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ a b c d e l hx hy hz
  obtain ⟨rfl, rfl⟩ := @Prod.mk.inj A Bool u a u' d (hf hx)
  obtain ⟨rfl, rfl⟩ := @Prod.mk.inj B Bool v b v' e (hg hy)
  obtain ⟨rfl, rfl⟩ := @Prod.mk.inj C Bool w c w' l (hk hz)
  exact ⟨rfl, rfl, rfl, rfl⟩

end TruthMines.Results.TriangularPacking
