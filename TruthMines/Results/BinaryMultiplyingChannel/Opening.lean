module

public import TruthMines.Results.BinaryMultiplyingChannel.Alphabet
public import TruthMines.Results.BinaryMultiplyingChannel.Rectangle

/-!
# Opening the rectangle

Test noncentrality in the independent source. Even with any additional
row label, the two conditional informations have the same normalized
lower bound. The zero branch is the L-shaped source. The credit of an
independent rectangle being zero puts an upper bound on the credit of
that branch.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

variable {U T D K : Type}

namespace Opening

abbrev Rect (U T D K : Type) := (Letter U T D × K) × Letter U T D

def test (z : Rect U T D K) := !central z.1.1 && !central z.2

private def edge (z : Elbow U T D × K) : Rect U T D K := ((lx z.1, z.2), ly z.1)

private theorem test_edge (z : Elbow U T D × K) : test (edge z) = false := by
  rcases z with ⟨a | b | c | d | e, k⟩ <;> rfl

private theorem covers (z : Rect U T D K) (h : test z = false) :
    ∃ w, edge w = z := by
  rcases z with ⟨⟨a | b | c, k⟩, d | e | f⟩ <;> try contradiction
  · exact ⟨(.inl (a, f), k), rfl⟩
  · exact ⟨(.inr (.inr (.inr (.inl (b, f)))), k), rfl⟩
  · exact ⟨(.inr (.inl (c, d)), k), rfl⟩
  · exact ⟨(.inr (.inr (.inr (.inr (c, e)))), k), rfl⟩
  · exact ⟨(.inr (.inr (.inl (c, f))), k), rfl⟩

private def put : D ⊕ T → Letter U T D := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private theorem injective_put : Function.Injective (put : D ⊕ T → Letter U T D) := by
  rintro (a | b) (c | d) he <;> simp [put] at he ⊢ <;> exact he

private theorem central_put (z : D ⊕ T) : central (put z : Letter U T D) = false := by
  cases z <;> rfl

private def onLeft (U : Type) (z : ((D ⊕ T) × K) × (D ⊕ T)) : Rect U T D K :=
  ((put z.1.1, z.1.2), put z.2)

private def onRight (U : Type) (z : ((D ⊕ T) × K) × (D ⊕ T)) : Rect U T D K :=
  ((put z.2, z.1.2), put z.1.1)

private def offLeft (z : ((D ⊕ T) × K) × U) : Rect U T D K :=
  ((put z.1.1, z.1.2), .inr (.inr z.2))

private def offRight (z : ((D ⊕ T) × K) × U) : Rect U T D K :=
  ((.inr (.inr z.2), z.1.2), put z.1.1)

theorem zero_views : ∃ e : Elbow U T D × K ≃ {z : Rect U T D K // test z = false},
    Same e (mark K lx) (piece test false Prod.fst) ∧
    Same e (forget K ly) (piece test false Prod.snd) := by
  let e : Elbow U T D × K ≃ {z : Rect U T D K // test z = false} :=
    branchEquiv edge (joint_elbow.marked _) test_edge covers
  exact ⟨e,fun _ _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl⟩

variable [Fintype U] [Fintype T] [Fintype D] [Fintype K] [Nonempty U] [Nonempty D]

theorem left_info :
    mass ((D ⊕ T) × K) * ent (mass (D ⊕ T)) (mass U) ≤
      info (test : Rect U T D K → _) Prod.fst := by
  apply info_learn test Prod.fst (onLeft U) offLeft (fun z ↦ (put z.1, z.2))
  · rintro ⟨⟨a, k⟩, b⟩ ⟨⟨c, l⟩, d⟩ he
    simpa [onLeft, injective_put.eq_iff] using he
  · rintro ⟨⟨a, k⟩, b⟩ ⟨⟨c, l⟩, d⟩ he
    simpa [offLeft, injective_put.eq_iff] using he
  · intro z; simp [test, onLeft, central_put]
  all_goals intro z; first | rfl | simp [test, offLeft, central]

theorem right_info :
    mass ((D ⊕ T) × K) * ent (mass (D ⊕ T)) (mass U) ≤
      info (test : Rect U T D K → _) Prod.snd := by
  apply info_learn test Prod.snd (onRight U) offRight (fun z ↦ put z.1)
  · rintro ⟨⟨a, k⟩, b⟩ ⟨⟨c, l⟩, d⟩ he
    simpa [onRight, injective_put.eq_iff, and_comm, and_left_comm, and_assoc] using he
  · rintro ⟨⟨a, k⟩, b⟩ ⟨⟨c, l⟩, d⟩ he
    simpa [offRight, injective_put.eq_iff, and_comm, and_left_comm, and_assoc] using he
  · intro z; simp [test, onRight, central_put]
  all_goals intro z; rfl

def bill (u t d : ℝ) : ℝ :=
  2 * ((d + t + u) ^ 2 - price * ((d + t) * ent (d + t) u))

theorem cap (L : Labels) :
    credit (mark L.type (lx : Elbow U T D → _)) (forget L.type ly) ≤
      bill (mass U) (mass T) (mass D) / mass (Elbow U T D) := by
  obtain ⟨e,hl,hr⟩ := zero_views (U := U) (T := T) (D := D) (K := L.type)
  have he : total (mark L.type (lx : Elbow U T D → _)) (forget L.type ly) =
      total (piece test false (Prod.fst : Rect U T D L.type → _)) (piece test false Prod.snd) :=
    total_congr e hl hr
  have hh := (joint_rectangle (Letter U T D × L.type) (Letter U T D)).paid_keep test
    (fun z ↦ !central z.1) (fun z ↦ !central z) (fun _ ↦ rfl) false left_info right_info
  rw [← he, total, total, rectangle_credit, mul_zero] at hh
  simp only [Letter, mass_prod, mass_sum] at hh
  rw [le_div_iff₀ (mass_pos _)]
  apply le_of_mul_le_mul_left _ (mass_pos L.type)
  unfold bill
  simp only [mass_prod, mass_sum]
  linarith

end Opening

end TruthMines.BMC
