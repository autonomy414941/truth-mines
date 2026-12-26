module

public import TruthMines.Results.IdealOscillation.Rows
public import TruthMines.Results.IdealOscillation.Power

/-!
# The lower bound at every odd power

On either widened region, separate the active marker from its
complement. The marker needs all three free scalar variables. On
its complement the marker quotient alone supplies the difference.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Core.Combinatorics

variable {W : Type} [Fintype W] [DecidableEq W] (J : Marker W)

def threshold := J.depth + Fintype.card W + 3

private def layer (T : Set (Tags W → ℕ)) (R H : Set Scalars) :=
  rect T R ∪ rect Tᶜ H

private theorem layer_deep {T : Set (Tags W → ℕ)} {R H : Set Scalars}
    (ht : Deep T (J.depth + Fintype.card W)) (hc : Deep Tᶜ (threshold J))
    (hr : Deep R 3) (hh : Deep H 0) : Deep (layer T R H) (threshold J) :=
  (ht.rect hr).join (hc.rect hh) (fun _ x y => y.1 x.1)

private theorem labelA :
    Deep (tagA J) (J.depth + Fintype.card W) ∧ Deep (tagA J)ᶜ (threshold J) := by
  have he : tagA J = rect (family J.D) Set.univ := by ext; simp [tagA,rect]
  have hc : (tagA J)ᶜ = rect (family J.D)ᶜ Set.univ := by ext; simp [tagA,rect]
  rw [hc,he]
  exact ⟨J.inside.rect (deep_all W), (J.outside.rect (deep_all W)).lower
    (by unfold threshold; omega)⟩

private theorem labelB :
    Deep (tagB J) (J.depth + Fintype.card W) ∧ Deep (tagB J)ᶜ (threshold J) := by
  have he : tagB J = rect Set.univ (family J.D) := by ext; simp [tagB,rect]
  have hc : (tagB J)ᶜ = rect Set.univ (family J.D)ᶜ := by ext; simp [tagB,rect]
  rw [hc,he]
  exact ⟨((deep_all W).rect J.inside).lower (by omega),
    ((deep_all W).rect J.outside).lower (by unfold threshold; omega)⟩

private theorem split_regions {k : ℕ} (hk : k%2 = 1) :
    ordinary (ideal J) k =
      (layer (tagA J) (regionA k) (flexA k) ∪ layer (tagB J) (regionB k) (flexB k)) ∪
        rect Set.univ (rest k) := by
  ext x
  rw [power_iff]
  constructor
  · rintro ⟨h,ha,hb⟩
    by_cases h₁ : right x ∈ regionA k
    · by_cases hm : left x ∈ tagA J
      · exact .inl (.inl (.inl ⟨hm,h₁⟩))
      exact .inl (.inl (.inr ⟨hm,h₁,mt ha hm⟩))
    by_cases h₂ : right x ∈ regionB k
    · by_cases hm : left x ∈ tagB J
      · exact .inl (.inr (.inl ⟨hm,h₂⟩))
      exact .inl (.inr (.inr ⟨hm,h₂,mt hb hm⟩))
    exact .inr ⟨Set.mem_univ _,h,h₁,h₂⟩
  have na (h : right x ∈ regionB k) (e : needA k (right x)) :=
    disjointAB (needA_region (quotaB h) e) h
  have nb (h : right x ∈ regionA k) (e : needB k (right x)) :=
    disjointAB h (needB_region hk (quotaA h) e)
  rintro (((⟨ht,h⟩ | ⟨_,h,hn⟩) | (⟨ht,h⟩ | ⟨_,h,hn⟩)) | ⟨_,h,h₁,h₂⟩)
  · exact ⟨quotaA h,fun _ => ht,fun e => False.elim (nb h e)⟩
  · exact ⟨quotaA h,fun e => False.elim (hn e),fun e => False.elim (nb h e)⟩
  · exact ⟨quotaB h,fun e => False.elim (na h e),fun _ => ht⟩
  · exact ⟨quotaB h,fun e => False.elim (na h e),fun e => False.elim (hn e)⟩
  exact ⟨h,fun e => False.elim (h₁ (needA_region h e)),
    fun e => False.elim (h₂ (needB_region hk h e))⟩

omit [Fintype W] [DecidableEq W] in
private theorem region_of {T : Set (Tags W → ℕ)} {R H : Set Scalars} {x : Exp W}
    (hh : H ⊆ R) (hx : x ∈ layer T R H) : right x ∈ R :=
  hx.elim (fun h => h.2) (fun h => hh h.2)

theorem odd_deep {k : ℕ} (hk : k%2 = 1) : Deep (ordinary (ideal J) k) (threshold J) := by
  rw [split_regions J hk]
  have ha := layer_deep J (labelA J).1 (labelA J).2 (regionA_deep k) (flexA_zero k)
  have hb := layer_deep J (labelB J).1 (labelB J).2 (regionB_deep k) (flexB_zero k)
  have hf : flexA k ⊆ regionA k := fun _ h => h.1
  have hg : flexB k ⊆ regionB k := fun _ h => h.1
  have hall := ((deep_all (Tags W)).rect (rest_zero k)).lower
    (show threshold J ≤ Fintype.card (Tags W) + 0 by
      rw [Fintype.card_sum]; unfold threshold; have := J.room; omega)
  apply (ha.join hb (fun _ x y => disjointAB (region_of hf x) (region_of hg y))).join hall
  rintro x (h | h) hz
  · exact hz.2.2.1 (region_of hf h)
  exact hz.2.2.2 (region_of hg h)

end TruthMines.Results.IdealOscillation
