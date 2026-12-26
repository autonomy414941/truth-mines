module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.TutteFiveFlowConjecture.Defs
public import TruthMines.Results.TutteFiveFlowConjecture.KleinFourFlow
public import TruthMines.Results.TutteFiveFlowConjecture.HoffmanCirculation
public import TruthMines.Results.TutteFiveFlowConjecture.CycleCoverAugmentation

/-!
# Jaeger's Nearly-`4`-Flow (`Φ₄⁺(G) ≤ 1`) Nowhere-Zero `5`-Flow Theorem

Proves `hasNowhereZeroIntFlow_five_of_kleinFour_singleDefectPair`: every bridgeless graph
admitting a nowhere-zero `(ZMod 2 × ZMod 2)`-flow outside at most one defect vertex pair `{s, t}`
admits a nowhere-zero integer `5`-flow.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Part 1: Jaeger's Single-Defect-Pair (`Φ₄⁺(G) ≤ 1`) Nowhere-Zero `5`-Flow Theorem -/

lemma klein_neg_eq_self : ∀ x : ZMod 2 × ZMod 2, -x = x := by decide

private lemma klein_sub_eq_add : ∀ x y : ZMod 2 × ZMod 2, x - y = x + y := by decide

private lemma kleinBasisMap_first :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → kleinBasisMap c₁ c₂ c₁ = (1, 0) := by decide

private lemma sum_option_univ {E A : Type} [Fintype E] [DecidableEq E] [AddCommMonoid A]
    (P : Option E → Prop) [DecidablePred P] (g : Option E → A) :
    (∑ x ∈ Finset.univ.filter P, g x) =
      (if P none then g none else 0) +
      (∑ e ∈ Finset.univ.filter (fun e : E => P (some e)), g (some e)) := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_option, Finset.sum_filter]

/-- **Jaeger's Single-Defect-Pair (`Φ₄⁺(G) ≤ 1`) Nowhere-Zero `5`-Flow Theorem**:
let `G` be any finite bridgeless oriented multigraph (`IsBridgeless G`, with arbitrary vertex
degrees), let `u₀, v₀ : V` be any two (not necessarily distinct) vertices, and let
`φ : E → ZMod 2 × ZMod 2` be a nowhere-zero edge valuation (`∀ e, φ e ≠ 0`) satisfying Kirchhoff
conservation at every vertex `v ∉ {u₀, v₀}`. Then `G` unconditionally admits a nowhere-zero integer
`5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_kleinFour_singleDefectPair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    (u₀ v₀ : V) {φ : E → ZMod 2 × ZMod 2}
    (hnz : ∀ e : E, φ e ≠ 0)
    (hcons : ∀ v : V, v ≠ u₀ → v ≠ v₀ →
      ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e =
      ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e) :
    HasNowhereZeroIntFlow G 5 := by
  let netIn : V → ZMod 2 × ZMod 2 := fun v =>
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e)
  have hnet_zero_outside : ∀ v : V, v ≠ u₀ → v ≠ v₀ → netIn v = 0 := by
    intro v hu hv
    dsimp [netIn]
    rw [hcons v hu hv, sub_self]
  have hsum_univ : (∑ v : V, netIn v) = 0 := by
    have h := sum_vertex_netFlow_eq_cut_diff G Finset.univ φ
    have hin_emp : inCutEdges G Finset.univ = ∅ := by
      ext e; simp [inCutEdges]
    have hout_emp : outCutEdges G Finset.univ = ∅ := by
      ext e; simp [outCutEdges]
    rw [hin_emp, hout_emp, Finset.sum_empty, sub_self] at h
    exact h
  by_cases hu0 : netIn u₀ = 0
  · -- Zero defect everywhere: `φ` is already a nowhere-zero Klein-four circulation on `G`
    have hall_zero : ∀ v : V, netIn v = 0 := by
      intro v
      by_cases hvu : v = u₀
      · rwa [hvu]
      · by_cases hvv : v = v₀
        · subst hvv
          have hrest : (∑ w ∈ Finset.univ.erase v, netIn w) = 0 := by
            refine Finset.sum_eq_zero fun w hw => ?_
            have hne_v : w ≠ v := (Finset.mem_erase.mp hw).1
            by_cases hwu : w = u₀
            · rwa [hwu]
            · exact hnet_zero_outside w hwu hne_v
          have hsplit := Finset.add_sum_erase Finset.univ netIn (Finset.mem_univ v)
          rw [hrest, add_zero, hsum_univ] at hsplit
          exact hsplit
        · exact hnet_zero_outside v hvu hvv
    have hφ_circ : IsCirculation G φ := fun v => sub_eq_zero.mp (hall_zero v)
    rcases (hasNowhereZeroIntFlow_four_iff_kleinFour G).mpr ⟨φ, hφ_circ, hnz⟩
      with ⟨f, hf_circ, hf_nzb⟩
    exact ⟨f, hf_circ, fun e => ⟨(hf_nzb e).1, lt_trans (hf_nzb e).2 (by norm_num)⟩⟩
  · -- Nonzero defect `c₁ = netIn u₀ ≠ 0`: must have `u₀ ≠ v₀` and `netIn v₀ = c₁`
    have huv_ne : u₀ ≠ v₀ := by
      intro heq
      subst heq
      have hrest : (∑ w ∈ Finset.univ.erase u₀, netIn w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne : w ≠ u₀ := (Finset.mem_erase.mp hw).1
        exact hnet_zero_outside w hne hne
      have hsplit := Finset.add_sum_erase Finset.univ netIn (Finset.mem_univ u₀)
      rw [hrest, add_zero, hsum_univ] at hsplit
      exact hu0 hsplit
    have hv0_eq : netIn v₀ = netIn u₀ := by
      have h1 := Finset.add_sum_erase Finset.univ netIn (Finset.mem_univ u₀)
      have hv_mem : v₀ ∈ Finset.univ.erase u₀ :=
        Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase u₀) netIn hv_mem
      have hrest : (∑ w ∈ (Finset.univ.erase u₀).erase v₀, netIn w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwv : w ≠ v₀ := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        exact hnet_zero_outside w hwu hwv
      rw [hrest, add_zero] at h2
      rw [← h2, hsum_univ] at h1
      have hneg : netIn v₀ = -netIn u₀ := eq_neg_of_add_eq_zero_right h1
      rw [hneg, klein_neg_eq_self]
    set c₁ := netIn u₀
    rcases klein_exists_second_nonzero c₁ hu0 with ⟨c₂, hc₂, h12⟩
    let α := kleinBasisMap c₁ c₂
    have hα0 : α 0 = 0 := kleinBasisMap_zero c₁ c₂
    have hαadd : ∀ x y, α (x + y) = α x + α y := kleinBasisMap_add c₁ c₂ hu0 hc₂ h12.symm
    have hαc1 : α c₁ = (1, 0) := kleinBasisMap_first c₁ c₂ hu0
    let Gp : OrientedGraph V (Option E) :=
      { src := fun x => match x with | none => u₀ | some e => G.src e
        dst := fun x => match x with | none => v₀ | some e => G.dst e }
    let φp : Option E → ZMod 2 × ZMod 2 := fun x =>
      match x with
      | none => (1, 0)
      | some e => α (φ e)
    have hφp_circ : IsCirculation Gp φp := by
      intro v
      rw [sum_option_univ (fun x => Gp.dst x = v) φp,
          sum_option_univ (fun x => Gp.src x = v) φp]
      dsimp [Gp, φp]
      rw [← map_sum_klein _ _ α hα0 hαadd, ← map_sum_klein _ _ α hα0 hαadd]
      by_cases hvu : v = u₀
      · subst hvu
        simp only [huv_ne.symm, ↓reduceIte, zero_add]
        have hd : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e =
            c₁ + ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
          dsimp [c₁, netIn]
          rw [klein_sub_eq_add, add_assoc]
          have hself : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
          rw [hself, add_zero]
        rw [hd, hαadd, hαc1]
      · by_cases hvv : v = v₀
        · subst hvv
          simp only [↓reduceIte, huv_ne, zero_add]
          have hs : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e =
              c₁ + ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e := by
            have hnv : netIn v = c₁ := hv0_eq
            rw [← hnv]
            dsimp [netIn]
            rw [klein_sub_eq_add, add_comm (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e),
              add_assoc]
            have hself : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
            rw [hself, add_zero]
          rw [hs, hαadd, hαc1]
        · simp only [Ne.symm hvv, Ne.symm hvu, ↓reduceIte, zero_add]
          rw [hcons v hvu hvv]
    let g₁ : Option E → ZMod 2 := fun x => (φp x).1
    let g₂ : Option E → ZMod 2 := fun x => (φp x).2
    have hg₁_circ : IsCirculation Gp g₁ := by
      intro v
      have h := congrArg Prod.fst (hφp_circ v)
      rwa [prod_fst_sum_zmod2, prod_fst_sum_zmod2] at h
    have hg₂_circ : IsCirculation Gp g₂ := by
      intro v
      have h := congrArg Prod.snd (hφp_circ v)
      rwa [prod_snd_sum_zmod2, prod_snd_sum_zmod2] at h
    rcases lift_zmod2_circulation_to_sign hg₁_circ with ⟨ψ₁, hψ₁_circ, hψ₁_abs, hψ₁_mod, _⟩
    rcases lift_zmod2_circulation_to_sign hg₂_circ with ⟨ψ₂, hψ₂_circ, hψ₂_abs, hψ₂_mod, hψ₂_zero⟩
    let fp : Option E → ℤ := fun x => ψ₁ x + 2 * ψ₂ x
    have hfp_circ : IsCirculation Gp fp := by
      intro v
      dsimp [fp]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v]
    have hfp_none_abs : |fp none| ≤ 1 := by
      have h20 : ψ₂ none = 0 := hψ₂_zero none (by dsimp [g₂, φp])
      have h1b := hψ₁_abs none
      dsimp [fp]
      rw [h20]
      simpa using h1b
    let f : E → ℤ := fun e => fp (some e)
    have hf_nzb : ∀ e : E, 1 ≤ |f e| ∧ |f e| ≤ 3 := by
      intro e
      have hb1 := hψ₁_abs (some e)
      have hb2 := hψ₂_abs (some e)
      rw [abs_le] at hb1 hb2
      have hφp_nz : φp (some e) ≠ 0 := by
        dsimp [φp, α]
        intro h0
        exact hnz e ((kleinBasisMap_eq_zero_iff c₁ c₂ hu0 hc₂ h12.symm (φ e)).mp h0)
      have hne0 : fp (some e) ≠ 0 := by
        intro h0
        dsimp [fp] at h0
        have hp10 : ψ₁ (some e) = 0 := by omega
        have hp20 : ψ₂ (some e) = 0 := by omega
        have hg10 : g₁ (some e) = 0 := by rw [← hψ₁_mod (some e), hp10]; simp
        have hg20 : g₂ (some e) = 0 := by rw [← hψ₂_mod (some e), hp20]; simp
        exact hφp_nz (Prod.ext hg10 hg20)
      refine ⟨abs_pos.mpr hne0, ?_⟩
      dsimp [f, fp]
      rw [abs_le]
      omega
    let flip : E → Bool := fun e => decide (f e < 0)
    set D := flipOrientation G flip
    rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
    refine ⟨flip, fun S => ?_⟩
    -- Relate `Gp`-cut conservation of `fp` to `D`-cut sums of `|f e|`
    have hbal_gp := circulation_cut_eq hfp_circ S
    dsimp only [inCutEdges, outCutEdges] at hbal_gp
    rw [sum_option_univ (fun x => Gp.src x ∉ S ∧ Gp.dst x ∈ S) fp,
        sum_option_univ (fun x => Gp.src x ∈ S ∧ Gp.dst x ∉ S) fp] at hbal_gp
    have hD_diff :
        (∑ e ∈ inCutEdges D S, |f e|) - (∑ e ∈ outCutEdges D S, |f e|) =
        (∑ e ∈ inCutEdges G S, f e) - (∑ e ∈ outCutEdges G S, f e) := by
      rw [inCutEdges, outCutEdges, inCutEdges, outCutEdges,
          Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [D, flipOrientation, flip]
      by_cases hneg : f e < 0 <;> by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
        simp [hneg, hs, hd, abs_of_neg, abs_of_nonneg, le_of_not_gt]
    have hcut_diff_le1 :
        |(∑ e ∈ inCutEdges D S, |f e|) - (∑ e ∈ outCutEdges D S, |f e|)| ≤ 1 := by
      rw [hD_diff]
      change |(∑ e ∈ Finset.univ.filter (fun e : E => Gp.src (some e) ∉ S ∧ Gp.dst (some e) ∈ S),
                fp (some e)) -
              (∑ e ∈ Finset.univ.filter (fun e : E => Gp.src (some e) ∈ S ∧ Gp.dst (some e) ∉ S),
                fp (some e))| ≤ 1
      have hnb := hfp_none_abs
      rw [abs_le] at hnb ⊢
      by_cases hn_in : Gp.src none ∉ S ∧ Gp.dst none ∈ S
      · simp [hn_in] at hbal_gp
        constructor <;> linarith
      · by_cases hn_out : Gp.src none ∈ S ∧ Gp.dst none ∉ S
        · simp [hn_out] at hbal_gp
          constructor <;> linarith
        · simp [hn_in, hn_out] at hbal_gp
          constructor <;> linarith
    set A := outCutEdges D S
    set B := inCutEdges D S
    have hA_lo : (A.card : ℤ) ≤ ∑ e ∈ A, |f e| := by
      calc
        (A.card : ℤ) = ∑ _e ∈ A, (1 : ℤ) := by simp
        _ ≤ ∑ e ∈ A, |f e| := Finset.sum_le_sum fun e _ => (hf_nzb e).1
    have hA_hi : ∑ e ∈ A, |f e| ≤ 3 * (A.card : ℤ) := by
      calc
        ∑ e ∈ A, |f e| ≤ ∑ _e ∈ A, (3 : ℤ) := Finset.sum_le_sum fun e _ => (hf_nzb e).2
        _ = 3 * (A.card : ℤ) := by simp [mul_comm]
    have hB_lo : (B.card : ℤ) ≤ ∑ e ∈ B, |f e| := by
      calc
        (B.card : ℤ) = ∑ _e ∈ B, (1 : ℤ) := by simp
        _ ≤ ∑ e ∈ B, |f e| := Finset.sum_le_sum fun e _ => (hf_nzb e).1
    have hB_hi : ∑ e ∈ B, |f e| ≤ 3 * (B.card : ℤ) := by
      calc
        ∑ e ∈ B, |f e| ≤ ∑ _e ∈ B, (3 : ℤ) := Finset.sum_le_sum fun e _ => (hf_nzb e).2
        _ = 3 * (B.card : ℤ) := by simp [mul_comm]
    rw [abs_le] at hcut_diff_le1
    have hAB1 : A.card ≤ 3 * B.card + 1 := by
      have : (A.card : ℤ) ≤ 3 * (B.card : ℤ) + 1 := by linarith
      exact_mod_cast this
    have hBA1 : B.card ≤ 3 * A.card + 1 := by
      have : (B.card : ℤ) ≤ 3 * (A.card : ℤ) + 1 := by linarith
      exact_mod_cast this
    have hcut_eq_D : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G flip S
    have hcard_sum : (cutEdges G S).card = A.card + B.card := by
      rw [← hcut_eq_D, card_cutEdges]
    have hnot_1 : (cutEdges G S).card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
      have hc0 : CrossesCut G S e₀ :=
        (mem_cutEdges_iff G S e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
      rcases hbr S e₀ hc0 with ⟨e', hne', hc'⟩
      have hm' : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hc'
      rw [he₀, Finset.mem_singleton] at hm'
      exact hne' hm'
    change (5 : ℤ) * |((A.card : ℤ) - (B.card : ℤ))| ≤ ((5 : ℤ) - 2) * ((cutEdges G S).card : ℤ)
    rw [hcard_sum]
    rcases le_or_gt 0 ((A.card : ℤ) - (B.card : ℤ)) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega

end TruthMines.Results.TutteFiveFlowConjecture
