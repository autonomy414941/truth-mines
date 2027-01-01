/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction

/-!
# Triangular Haar coordinate changes

An update by a left and right translate of a link or its inverse preserves
Haar when its multipliers depend only on the other coordinates. Applying
such updates in descending rank implements the simultaneous triangular
word substitution as a homeomorphism preserving the product Haar measure.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Filter

namespace TruthMines.Results.YangMills4DMassGap.TriangularHaar

variable {E G : Type*} [DecidableEq E] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- One occurrence with its orientation sign, between fixed multipliers. -/
def affine (a b : G) (positive : Bool) (u : G) : G :=
  a * (if positive then u else u⁻¹) * b

def affineInv (a b : G) (positive : Bool) (v : G) : G :=
  if positive then a⁻¹ * v * b⁻¹ else b * v⁻¹ * a

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem affineInv_affine (a b : G) (s : Bool) (u : G) :
    affineInv a b s (affine a b s u) = u := by
  cases s <;> simp [affine, affineInv, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem affine_affineInv (a b : G) (s : Bool) (v : G) :
    affine a b s (affineInv a b s v) = v := by
  cases s <;> simp [affine, affineInv, mul_assoc]

/-- Dependence on the coordinates other than the distinguished coordinate. -/
def OutsideCoordinate (e : E) (A : (E → G) → G) : Prop :=
  ∀ u v, (∀ f, f ≠ e → u f = v f) → A u = A v

def changeCoordinate (e : E) (A B : (E → G) → G) (s : Bool) (u : E → G) : E → G :=
  Function.update u e (affine (A u) (B u) s (u e))

def undoCoordinate (e : E) (A B : (E → G) → G) (s : Bool) (u : E → G) : E → G :=
  Function.update u e (affineInv (A u) (B u) s (u e))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem changeCoordinate_other (e f : E) (hf : f ≠ e) (A B : (E → G) → G)
    (s : Bool) (u : E → G) : changeCoordinate e A B s u f = u f :=
  Function.update_of_ne hf _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem undoCoordinate_other (e f : E) (hf : f ≠ e) (A B : (E → G) → G)
    (s : Bool) (u : E → G) : undoCoordinate e A B s u f = u f :=
  Function.update_of_ne hf _ _

/-- The genuine homeomorphism of the full configuration space for a
single conditional coordinate change. -/
def coordinateHomeomorph (e : E) (A B : (E → G) → G) (s : Bool)
    (hA : OutsideCoordinate e A) (hB : OutsideCoordinate e B)
    (hcA : Continuous A) (hcB : Continuous B) : (E → G) ≃ₜ (E → G) where
  toFun := changeCoordinate e A B s
  invFun := undoCoordinate e A B s
  left_inv u := by
    have ha := hA (changeCoordinate e A B s u) u
      (fun f hf => changeCoordinate_other e f hf A B s u)
    have hb := hB (changeCoordinate e A B s u) u
      (fun f hf => changeCoordinate_other e f hf A B s u)
    funext f
    by_cases hf : f = e
    · subst f
      change Function.update (changeCoordinate e A B s u) e
        (affineInv _ _ s (changeCoordinate e A B s u e)) e = u e
      rw [Function.update_self, ha, hb]
      simp only [changeCoordinate, Function.update_self, affineInv_affine]
    · rw [undoCoordinate_other _ _ hf, changeCoordinate_other _ _ hf]
  right_inv u := by
    have ha := hA (undoCoordinate e A B s u) u
      (fun f hf => undoCoordinate_other e f hf A B s u)
    have hb := hB (undoCoordinate e A B s u) u
      (fun f hf => undoCoordinate_other e f hf A B s u)
    funext f
    by_cases hf : f = e
    · subst f
      change Function.update (undoCoordinate e A B s u) e
        (affine _ _ s (undoCoordinate e A B s u e)) e = u e
      rw [Function.update_self, ha, hb]
      simp only [undoCoordinate, Function.update_self, affine_affineInv]
    · rw [changeCoordinate_other _ _ hf, undoCoordinate_other _ _ hf]
  continuous_toFun := by
    apply continuous_pi
    intro f
    by_cases hf : f = e
    · subst f
      simp only [changeCoordinate, Function.update_self]
      cases s
      · change Continuous (fun u : E → G => A u * (u e)⁻¹ * B u)
        fun_prop
      · change Continuous (fun u : E → G => A u * u e * B u)
        fun_prop
    · simpa only [changeCoordinate_other _ _ hf] using continuous_apply f
  continuous_invFun := by
    apply continuous_pi
    intro f
    by_cases hf : f = e
    · subst f
      simp only [undoCoordinate, Function.update_self]
      cases s
      · change Continuous (fun u : E → G => B u * (u e)⁻¹ * A u)
        fun_prop
      · change Continuous (fun u : E → G => (A u)⁻¹ * u e * (B u)⁻¹)
        fun_prop
    · simpa only [undoCoordinate_other _ _ hf] using continuous_apply f

section Measure

variable [Fintype E] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [Measure.IsInvInvariant μ]

omit [SecondCountableTopology G] [IsProbabilityMeasure μ] in
private theorem measurePreserving_affine (a b : G) (s : Bool) :
    MeasurePreserving (affine a b s) μ μ := by
  cases s
  · exact (measurePreserving_mul_right μ b).comp
      ((measurePreserving_mul_left μ a).comp (Measure.measurePreserving_inv μ))
  · exact (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)

/-- Single-coordinate conditional Haar substitution, proved using the
native product split and skew-product theorem. -/
theorem measurePreserving_changeCoordinate (e : E) (A B : (E → G) → G) (s : Bool)
    (hA : OutsideCoordinate e A) (hB : OutsideCoordinate e B)
    (hcA : Continuous A) (hcB : Continuous B) :
    MeasurePreserving (changeCoordinate e A B s)
      (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => μ) := by
  classical
  let p : E → Prop := fun f => f ≠ e
  let S := {f : E // p f}
  let T := {f : E // ¬p f}
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G) p
  let μS := Measure.pi fun _ : S => μ
  let μT := Measure.pi fun _ : T => μ
  have hsplit : MeasurePreserving split (Measure.pi fun _ : E => μ) (μS.prod μT) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : E => μ) p
  let base (u : S → G) : E → G := split.symm (u,fun _ : T => 1)
  have hbase : Measurable base :=
    split.symm.measurable.comp (measurable_id.prodMk measurable_const)
  let Ψ (z : (S → G) × (T → G)) : T → G :=
    fun f => affine (A (base z.1)) (B (base z.1)) s (z.2 f)
  have hΨ : Measurable Ψ := by
    apply Measurable.of_eval
    intro f
    have ha : Measurable (fun z : (S → G) × (T → G) => A (base z.1)) :=
      hcA.measurable.comp (hbase.comp measurable_fst)
    have hb : Measurable (fun z : (S → G) × (T → G) => B (base z.1)) :=
      hcB.measurable.comp (hbase.comp measurable_fst)
    have hv : Measurable (fun z : (S → G) × (T → G) => z.2 f) :=
      (measurable_pi_apply f).comp measurable_snd
    cases s
    · change Measurable (fun z : (S → G) × (T → G) =>
        A (base z.1) * (z.2 f)⁻¹ * B (base z.1))
      fun_prop
    · change Measurable (fun z : (S → G) × (T → G) =>
        A (base z.1) * z.2 f * B (base z.1))
      fun_prop
  have hΨfiber (u : S → G) : MeasurePreserving (fun v : T → G => Ψ (u,v)) μT μT := by
    exact measurePreserving_pi (μ := fun _ : T => μ) (ν := fun _ : T => μ)
      (f := fun _ => affine (A (base u)) (B (base u)) s)
      (fun _ => measurePreserving_affine μ _ _ _)
  have hskew : MeasurePreserving (fun z => (z.1, Ψ z)) (μS.prod μT) (μS.prod μT) :=
    (MeasurePreserving.id μS).skew_product hΨ (ae_of_all _ fun u => (hΨfiber u).map_eq)
  have heq : changeCoordinate e A B s =
      split.symm ∘ (fun z => (z.1, Ψ z)) ∘ split := by
    funext u f
    have hsame (j : E) (hj : j ≠ e) : base (split u).1 j = u j := by
      unfold base
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : E => G) p _ hj]
      rfl
    have ha := hA (base (split u).1) u hsame
    have hb := hB (base (split u).1) u hsame
    by_cases hf : f = e
    · subst f
      rw [changeCoordinate, Function.update_self]
      change affine (A u) (B u) s (u e) =
        split.symm ((split u).1, Ψ (split u)) e
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : E => G) p _ (show ¬p e from fun he => he rfl)]
      change _ = affine (A (base (split u).1)) (B (base (split u).1)) s ((split u).2 _)
      rw [ha,hb]
      rfl
    · rw [changeCoordinate_other _ _ hf]
      change u f = split.symm ((split u).1, Ψ (split u)) f
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos (fun _ : E => G) p _ hf]
      rfl
  rw [heq]
  exact hsplit.symm.comp (hskew.comp hsplit)

end Measure

/-- Multipliers at swept coordinate e are functions only of unswept
coordinates and the swept coordinates of strictly lower rank. -/
def DependsBelow (S : Finset E) (rank : E → ℕ) (A : E → (E → G) → G) : Prop :=
  ∀ e ∈ S, ∀ u v, (∀ f, (f ∉ S ∨ rank f < rank e) → u f = v f) → A e u = A e v

def triangularChange (S : Finset E) (A B : E → (E → G) → G) (sign : E → Bool)
    (u : E → G) : E → G :=
  fun e => if e ∈ S then affine (A e u) (B e u) (sign e) (u e) else u e

variable [Fintype E] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [Measure.IsInvInvariant μ]

/-- Descending triangular substitution: a simultaneous change of the
selected coordinates is a genuine product-Haar-preserving homeomorphism. -/
theorem exists_triangularHomeomorph (S : Finset E) (rank : E → ℕ)
    (A B : E → (E → G) → G) (sign : E → Bool)
    (hA : DependsBelow S rank A) (hB : DependsBelow S rank B)
    (hcA : ∀ e, Continuous (A e)) (hcB : ∀ e, Continuous (B e)) :
    ∃ H : (E → G) ≃ₜ (E → G),
      (∀ u, H u = triangularChange S A B sign u) ∧
      MeasurePreserving H (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => μ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨e,he,hmax⟩ := exists_max_image S rank hS
      let S₀ := S.erase e
      have houtA : OutsideCoordinate e (A e) := by
        intro u v huv
        apply hA e he u v
        intro f hf
        have hne : f ≠ e := by
          intro h
          subst f
          rcases hf with hf | hf
          · exact hf he
          · exact (lt_irrefl _) hf
        exact huv f hne
      have houtB : OutsideCoordinate e (B e) := by
        intro u v huv
        apply hB e he u v
        intro f hf
        have hne : f ≠ e := by
          intro h
          subst f
          rcases hf with hf | hf
          · exact hf he
          · exact (lt_irrefl _) hf
        exact huv f hne
      let H₁ := coordinateHomeomorph e (A e) (B e) (sign e) houtA houtB (hcA e) (hcB e)
      have h₁ : MeasurePreserving H₁ (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => μ) :=
        measurePreserving_changeCoordinate μ e (A e) (B e) (sign e) houtA houtB (hcA e) (hcB e)
      have hA₀ : DependsBelow S₀ rank A := by
        intro f hf u v huv
        apply hA f (mem_of_mem_erase hf) u v
        intro j hj
        exact huv j (hj.imp_left fun h => fun hj' => h (mem_of_mem_erase hj'))
      have hB₀ : DependsBelow S₀ rank B := by
        intro f hf u v huv
        apply hB f (mem_of_mem_erase hf) u v
        intro j hj
        exact huv j (hj.imp_left fun h => fun hj' => h (mem_of_mem_erase hj'))
      obtain ⟨H₀,h₀,hmp₀⟩ := ih S₀ (erase_ssubset he) hA₀ hB₀
      refine ⟨H₁.trans H₀,?_,hmp₀.comp h₁⟩
      intro u
      change H₀ (H₁ u) = _
      rw [h₀]
      funext f
      by_cases hf : f = e
      · subst f
        have hn : e ∉ S₀ := by simp [S₀]
        simp only [triangularChange, hn, he, ite_false, ite_true]
        change changeCoordinate e (A e) (B e) (sign e) u e = _
        simp [changeCoordinate]
      · by_cases hfS : f ∈ S
        · have hf₀ : f ∈ S₀ := mem_erase.mpr ⟨hf,hfS⟩
          have hdep (j : E) (hj : j ∉ S ∨ rank j < rank f) : H₁ u j = u j := by
            have hje : j ≠ e := fun h => by
              subst j
              rcases hj with hj | hj
              · exact hj he
              · exact (not_lt_of_ge (hmax f hfS)) hj
            exact changeCoordinate_other e j hje _ _ _ _
          have ha := hA f hfS (H₁ u) u hdep
          have hb := hB f hfS (H₁ u) u hdep
          have hv : H₁ u f = u f := changeCoordinate_other e f hf _ _ _ _
          simp [triangularChange,hf₀,hfS,ha,hb,hv]
        · have hf₀ : f ∉ S₀ := fun h => hfS (mem_of_mem_erase h)
          simp only [triangularChange,hf₀,hfS,ite_false]
          exact changeCoordinate_other e f hf _ _ _ _
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      refine ⟨Homeomorph.refl _, ?_, MeasurePreserving.id _⟩
      intro u
      funext f
      simp [triangularChange]

end TruthMines.Results.YangMills4DMassGap.TriangularHaar
