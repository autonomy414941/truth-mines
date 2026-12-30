module

public import TruthMines.Results.GaleExterior.Cuts

/-! Coordinates of the wedge pairing and exact orthogonality. -/

public section

namespace TruthMines.Results.GaleExterior

open Finset Module exteriorPower

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrder ι] [Fintype ι] {d h c : ℕ}

variable [Module.Finite K V]

lemma eval_complement (b : Basis ι K V)
    (vol : ⋀[K]^(finrank K V) V ≃ₗ[K] K)
    (e : d + h = finrank K V) (en : d + h = Fintype.card ι)
    (J : Set.powersetCard ι h) (x : ⋀[K]^d V) :
    wedgePairing vol e x (b.exteriorPower h J) = 0 ↔
      (b.exteriorPower d).repr x (Set.powersetCard.compl en J) = 0 := by
  let I := Set.powersetCard.compl en J
  let f := (wedgePairing vol e).flip (b.exteriorPower h J)
  have hf : f = ((b.exteriorPower d).coord I).smulRight (f (b.exteriorPower d I)) := by
    apply (b.exteriorPower d).ext
    intro L
    by_cases hL : L = I
    · subst L
      simp
    · have hd : ¬ Disjoint L.val J.val := (Set.powersetCard.disjoint_iff_eq_compl en).not.mpr hL
      rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self_apply,
        ite_eq_right hL, zero_smul]
      change wedgePairing vol e (b.exteriorPower d L) (b.exteriorPower h J) = 0
      rw [wedgePairing, LinearMap.compr₂_apply, wedge_apply_of_not_disjoint b hd, map_zero]
  have hn : f (b.exteriorPower d I) ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (wedgePairing vol e).toPerfPair.surjective ((b.exteriorPower h).coord J)
    have hfy : f y = 0 := by rw [hf, LinearMap.smulRight_apply, hz, smul_zero]
    change wedgePairing vol e y = _ at hy
    change wedgePairing vol e y (b.exteriorPower h J) = 0 at hfy
    simp [hy] at hfy
  change f x = 0 ↔ _
  rw [hf, LinearMap.smulRight_apply, Basis.coord_apply, smul_eq_mul,
      mul_eq_zero, or_iff_left hn]

lemma complement_count (B : Finset ι) (en : d + h = Fintype.card ι)
    (J : Set.powersetCard ι h) :
    #(B ∩ (Set.powersetCard.compl en J).val) < c ↔ #B + 1 - c ≤ #(B ∩ J.val) := by
  rw [Set.powersetCard.coe_compl, ← sdiff_eq_inter_compl]
  have := card_inter_add_card_sdiff B J.val
  omega

lemma orthogonal_iff (b : Basis ι K V) (B : Finset ι)
    (vol : ⋀[K]^(finrank K V) V ≃ₗ[K] K)
    (e : d + h = finrank K V) (x : ⋀[K]^d V) :
    x ∈ cut b B d c ↔ ∀ y ∈ cut b B h (#B + 1 - c), wedgePairing vol e x y = 0 := by
  have en : d + h = Fintype.card ι := e.trans (finrank_eq_card_basis b)
  rw [mem_cut]
  constructor
  · intro hx y hy
    rw [mem_cut] at hy
    rw [← (b.exteriorPower h).sum_repr y, map_sum]
    apply sum_eq_zero
    intro J _
    rw [map_smul]
    rcases lt_or_ge #(B ∩ J.val) (#B + 1 - c) with hj | hj
    · rw [hy J hj, zero_smul]
    · rw [(eval_complement b vol e en J x).mpr
        (hx _ ((complement_count B en J).mpr hj)), smul_zero]
  · intro horth I
    obtain ⟨J, rfl⟩ := (Set.powersetCard.compl en).surjective I
    intro hJ
    exact (eval_complement b vol e en J x).mp
      (horth _ ((basis_mem_cut b B J).mpr ((complement_count B en J).mp hJ)))

end TruthMines.Results.GaleExterior
