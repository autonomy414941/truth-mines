/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.LangNagata

/-! The weighted homogeneous-system version of the Tsen--Lang
dimension theorem. It is the condition sum_j d_j^i < n, rather
than the equal-degree estimate r*d^i < n. -/

@[expose] public noncomputable section

open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w
variable {K : Type u} [Field K]

/-- The homogeneous-system property with an individual positive
degree for each equation. This is the weighted system formulation
of diophantine dimension. -/
def HasWeightedCi (K : Type u) [Field K] (i : ℕ) : Prop :=
  ∀ n r : ℕ, ∀ d : Fin r → ℕ, (∀ j, 0 < d j) →
    (∑ j, d j ^ i) < n →
      ∀ f : Fin r → MvPolynomial (Fin n) K, (∀ j, (f j).IsHomogeneous (d j)) →
        ∃ x : Fin n → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0

/-- The property for arbitrary finite equation and variable indices. -/
theorem HasWeightedCi.exists_common_zero {i : ℕ} (hK : HasWeightedCi K i)
    {ι : Type v} {J : Type w} [Fintype ι] [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 0 < d j)
    (hn : (∑ j, d j ^ i) < Fintype.card ι)
    (f : J → MvPolynomial ι K) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    ∃ x : ι → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  let e := Fintype.equivFin ι
  let a := Fintype.equivFin J
  let D (j : Fin (Fintype.card J)) := d (a.symm j)
  let F (j : Fin (Fintype.card J)) := rename e (f (a.symm j))
  have hsum : ∑ j, D j ^ i = ∑ j, d j ^ i :=
    Equiv.sum_comp a.symm (fun j => d j ^ i)
  obtain ⟨x,hx,hz⟩ := hK _ _ D (fun j => hd (a.symm j)) (hsum ▸ hn) F
    (fun j => (hf (a.symm j)).rename_isHomogeneous)
  refine ⟨x ∘ e,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    have h := congrFun he (e.symm j)
    simpa [Function.comp_apply] using h
  · intro j
    have h := hz (a j)
    change eval x (rename e (f (a.symm (a j)))) = 0 at h
    rw [a.symm_apply_apply] at h
    rwa [← eval_rename]

/-- The weighted property implies the ordinary C_i property. -/
theorem HasWeightedCi.isCiField {i : ℕ} (hK : HasWeightedCi K i) : IsCiField K i := by
  intro n d hd hn f hf
  obtain ⟨x,hx,hz⟩ := hK.exists_common_zero (J := Unit) (fun _ => d) (fun _ => hd)
    (by simpa using hn) (fun _ => f) (fun _ => hf)
  exact ⟨x,hx,hz ()⟩

/-- The weighted C_0 property follows from the actual common-zero
dimension theorem over algebraically closed fields. -/
theorem hasWeightedCi_zero_of_isAlgClosed [IsAlgClosed K] : HasWeightedCi K 0 := by
  intro n r d hd hn f hf
  apply exists_nonzero_common_zero f
  · simpa using hn
  · intro j; exact homogeneous_eval_zero _ (hf j) (hd j)

/-- Finite fields satisfy the weighted C_1 property by genuine
Chevalley--Warning divisibility, including systems of different
positive degrees. -/
theorem hasWeightedCi_one_of_finite [Finite K] : HasWeightedCi K 1 := by
  classical
  let := Fintype.ofFinite K
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  intro n r d hd hn f hf
  have ht : (∑ j, (f j).totalDegree) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ j, d j := Finset.sum_le_sum (fun j _ => (hf j).totalDegree_le)
      _ < n := by simpa using hn
  have hdiv := char_dvd_card_solutions_of_fintype_sum_lt (ringChar K) ht
  by_contra hnone
  letI : DecidablePred (fun x : Fin n → K => ∀ j : Fin r, eval x (f j) = 0) :=
    fun _ => Fintype.decidableForallFintype
  let Z := {x : Fin n → K // ∀ j, eval x (f j) = 0}
  let z : Z := ⟨0,fun j => homogeneous_eval_zero _ (hf j) (hd j)⟩
  have hs (x : Z) : x = z := by
    apply Subtype.ext
    by_contra hh
    exact hnone ⟨x,hh,x.prop⟩
  have : Unique Z := ⟨⟨z⟩,hs⟩
  have hone : Fintype.card Z = 1 := Fintype.card_unique
  change ringChar K ∣ Fintype.card Z at hdiv
  rw [hone] at hdiv
  exact (CharP.char_is_prime K (ringChar K)).ne_one (Nat.dvd_one.mp hdiv)

/-- Invariance of the weighted homogeneous-system property under
genuine field isomorphisms. -/
theorem HasWeightedCi.of_ringEquiv {i : ℕ} (hK : HasWeightedCi K i)
    {L : Type v} [Field L] (e : K ≃+* L) : HasWeightedCi L i := by
  intro n r d hd hn f hf
  obtain ⟨x,hx,hz⟩ := hK n r d hd hn
    (fun j => MvPolynomial.map e.symm.toRingHom (f j)) (fun j => (hf j).map e.symm.toRingHom)
  refine ⟨e ∘ x,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    apply e.injective
    simpa [Function.comp_apply] using congrFun he j
  · intro j
    have hh := congrArg e (hz j)
    change e.toRingHom (MvPolynomial.eval x (MvPolynomial.map e.symm.toRingHom (f j))) = e 0 at hh
    rw [MvPolynomial.map_eval,MvPolynomial.map_map,map_zero] at hh
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id L := by ext; simp
    rwa [he,MvPolynomial.map_id] at hh

end TruthMines.Core.FieldTheory.C1
