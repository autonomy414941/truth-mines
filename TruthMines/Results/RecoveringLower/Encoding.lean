module

public import TruthMines.Results.RecoveringLower.Separation
public import TruthMines.Results.RecoveringSets.Statement

/-!
# Recovering sets on any larger ground set
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

open TruthMines.RecoveringSets

variable {k t n : ℕ} (f : Site k t ↪ Fin n)

def encode (x : Word k t) : Finset (Fin n) :=
  (univ.filter (fun i ↦ read x i)).map f

theorem mem_encode (i : Site k t) (x : Word k t) :
    f i ∈ encode f x ↔ read x i = true := by
  rw [encode,mem_map']
  simp

theorem encode_injective : Function.Injective (encode f) := by
  intro x y he
  have hh (i : Site k t) : read x i = read y i := by
    have hu : read x i = true ↔ read y i = true := by
      rw [← mem_encode f,← mem_encode f,he]
    simpa using hu
  exact Prod.ext (funext fun i ↦ hh (.inl i)) (funext fun j ↦ hh (.inr (.inr j)))

variable {S : Finset (Word k t)}

private theorem output_separates (hs : S ⊆ pool k t)
    (hf : ∀ e ∈ forbidden k t, ¬ e ⊆ S) (b : Bool)
    (op : Finset (Fin n) → Finset (Fin n) → Finset (Fin n))
    (ho : ∀ x y r s, op (encode f x) (encode f y) = op (encode f r) (encode f s) →
      Agree b x y r s) :
    Separates (fun a : ↥(S.image (encode f)) × ↥(S.image (encode f)) ↦ op a.1.val a.2.val) := by
  choose g hg he using fun a : ↥(S.image (encode f)) ↦ mem_image.mp a.property
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← he,← he y,h]
  intro x y r s hxy hxr hxs hyr hys hrs
  change op x.val y.val ≠ op r.val s.val ∧ op x.val y.val ≠ op x.val r.val
  rw [← he x,← he y,← he r,← he s]
  constructor
  · intro h
    exact disjoint_ne hs hf (hg x) (hg y) (hg r) (hg s) (hi.ne hxy) (hi.ne hxr)
      (hi.ne hxs) (hi.ne hyr) (hi.ne hys) (hi.ne hrs) (ho _ _ _ _ h)
  intro h
  exact shared_ne hs hf (hg x) (hg y) (hg r) (hi.ne hxy) (hi.ne hxr)
    (hi.ne hyr) (ho _ _ _ _ h)

theorem encoded_recovering (hs : S ⊆ pool k t)
    (hf : ∀ e ∈ forbidden k t, ¬ e ⊆ S) : Recovering (S.image (encode f)) := by
  constructor
  · apply output_separates f hs hf true (fun a c ↦ unions id (a,c))
    intro x y r s he i
    have hh := Finset.ext_iff.mp he (f i)
    simpa only [unions,id_eq,mem_union,mem_encode,same] using hh
  apply output_separates f hs hf false (fun a c ↦ meets id (a,c))
  intro x y r s he i
  have hh := not_congr (Finset.ext_iff.mp he (f i))
  simp only [meets,id_eq,mem_inter,mem_encode] at hh
  unfold same
  revert hh
  cases read x i <;> cases read y i <;> cases read r i <;> cases read s i <;> simp

end TruthMines.RecoveringLower
