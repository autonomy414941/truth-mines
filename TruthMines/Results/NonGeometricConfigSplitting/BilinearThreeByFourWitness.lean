module

public import Mathlib.Data.Nat.Prime.Infinite
public import TruthMines.Results.NonGeometricConfigSplitting.MultiColorAveraging

/-!
# Proof of Non-SRG Non-Reducibility and Logarithmic Splitting for `H_p(3, 4)`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NonGeometricConfigSplitting

open TruthMines.Results.CliqueGeometrySplitting
open scoped BigOperators Matrix

private lemma matRank3x4_eq_zero_iff {p : ℕ} [Fact (Nat.Prime p)] (A : Bilinear3x4Vertex p) :
    matRank3x4 A = 0 ↔ A = 0 := by
  have h := (bilinear3x4HomogeneousConfig p).color_diag_iff 0 A
  change matRank3x4 (A - 0) = 0 ↔ 0 = A at h
  rw [sub_zero] at h
  simpa [eq_comm] using h

private lemma card_commonNeighbors_bilinear3x4FusionGraph
    {p : ℕ} [Fact (Nat.Prime p)] (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S) (c : Fin 4) :
    Fintype.card ((bilinear3x4FusionGraph p S h0).commonNeighbors 0 (diag3x4 p c)) =
      ∑ i ∈ S, ∑ j ∈ S, (bilinear3x4HomogeneousConfig p).p c i j := by
  classical
  let cfg := bilinear3x4HomogeneousConfig p
  let G := bilinear3x4FusionGraph p S h0
  let W := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
    (fun w => cfg.color 0 w ∈ S ∧ cfg.color w (diag3x4 p c) ∈ S)
  have hCardEq : Fintype.card (G.commonNeighbors 0 (diag3x4 p c)) = W.card := by
    rw [Fintype.card_of_finset' W]
    intro w
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_commonNeighbors]
    change (cfg.color 0 w ∈ S ∧ cfg.color w (diag3x4 p c) ∈ S) ↔
      (cfg.color 0 w ∈ S ∧ cfg.color (diag3x4 p c) w ∈ S)
    have hSymm : cfg.color (diag3x4 p c) w = cfg.color w (diag3x4 p c) := by
      change matRank3x4 (w - diag3x4 p c) = matRank3x4 (diag3x4 p c - w)
      rw [← matRank3x4_neg (diag3x4 p c - w), neg_sub]
    rw [hSymm]
  rw [hCardEq]
  have h0c : cfg.color 0 (diag3x4 p c) = c := by
    change matRank3x4 (diag3x4 p c - 0) = c
    rw [sub_zero, matRank3x4_diag3x4]
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := W) (t := S ×ˢ S)
    (g := fun w => (cfg.color 0 w, cfg.color w (diag3x4 p c)))
  have hAll : W.filter (fun w => (cfg.color 0 w, cfg.color w (diag3x4 p c)) ∈ S ×ˢ S) = W := by
    refine Finset.filter_true_of_mem fun w hw => ?_
    exact Finset.mem_product.2 (Finset.mem_filter.1 hw).2
  rw [hAll] at hPart
  rw [← hPart, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [← cfg.coherent i j h0c]
  congr 1; ext w
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hi, h2 ▸ hj⟩, h1, h2⟩

/-- **Non-reducibility to Strongly Regular Graphs**: for every prime `p`, no individual
constituent relation `{1}`, `{2}`, `{3}` and no proper nonempty fusion `{1, 2}`, `{1, 3}`, `{2, 3}`
of `H_p(3, 4)` is a strongly regular graph (`SimpleGraph.IsSRGWith`). -/
theorem bilinear3x4Rank4PCC_fusion_not_srg_proof (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S)
    (hNe : S.Nonempty) (hProper : S ≠ ({1, 2, 3} : Finset (Fin 4)))
    (n k ℓ μ : ℕ) :
    ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ := by
  intro hSRG
  let G := bilinear3x4FusionGraph p S h0
  let q : ℤ := (p : ℤ)
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rcases Nat.exists_eq_add_of_le hp2 with ⟨t, ht_eq⟩
  have hq : q = 2 + (t : ℤ) := by dsimp [q]; omega
  have hDiagNe : ∀ c : Fin 4, c ≠ 0 → (0 : Bilinear3x4Vertex p) ≠ diag3x4 p c := by
    intro c hc hEq
    have : matRank3x4 (diag3x4 p c) = matRank3x4 (0 : Bilinear3x4Vertex p) := by rw [← hEq]
    rw [matRank3x4_diag3x4, (matRank3x4_eq_zero_iff 0).2 rfl] at this
    exact hc this
  have hAdjIff : ∀ c : Fin 4, G.Adj 0 (diag3x4 p c) ↔ c ∈ S := by
    intro c
    change matRank3x4 (diag3x4 p c - 0) ∈ S ↔ c ∈ S
    rw [sub_zero, matRank3x4_diag3x4]
  have hCN : ∀ c : Fin 4,
      (Fintype.card (G.commonNeighbors 0 (diag3x4 p c)) : ℤ) =
        ∑ i ∈ S, ∑ j ∈ S, bilinear3x4ParamZ q c i j := by
    intro c
    rw [card_commonNeighbors_bilinear3x4FusionGraph S h0 c]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact bilinear3x4_p_eq c i j
  by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;>
    by_cases h3 : (3 : Fin 4) ∈ S
  · apply hProper
    ext x; fin_cases x <;> simp [h0, h1, h2, h3]
  · have hEqS : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) :=
      (hSRG.of_adj 0 (diag3x4 p 1) ((hAdjIff 1).2 h1)).trans
        (hSRG.of_adj 0 (diag3x4 p 2) ((hAdjIff 2).2 h2)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 2, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1, 2} : Finset (Fin 4)), ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({1, 2} : Finset (Fin 4)), ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_adj 0 (diag3x4 p 1) ((hAdjIff 1).2 h1)).trans
        (hSRG.of_adj 0 (diag3x4 p 3) ((hAdjIff 3).2 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1, 3} : Finset (Fin 4)), ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({1, 3} : Finset (Fin 4)), ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_not_adj (hDiagNe 2 (by decide)) (mt (hAdjIff 2).1 h2)).trans
        (hSRG.of_not_adj (hDiagNe 3 (by decide)) (mt (hAdjIff 3).1 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 2, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1} : Finset (Fin 4)), ∑ j ∈ ({1} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) -
        (∑ i ∈ ({1} : Finset (Fin 4)), ∑ j ∈ ({1} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_adj 0 (diag3x4 p 2) ((hAdjIff 2).2 h2)).trans
        (hSRG.of_adj 0 (diag3x4 p 3) ((hAdjIff 3).2 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 2, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) -
        (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_not_adj (hDiagNe 1 (by decide)) (mt (hAdjIff 1).1 h1)).trans
        (hSRG.of_not_adj (hDiagNe 3 (by decide)) (mt (hAdjIff 3).1 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({2} : Finset (Fin 4)), ∑ j ∈ ({2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({2} : Finset (Fin 4)), ∑ j ∈ ({2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) :=
      (hSRG.of_not_adj (hDiagNe 1 (by decide)) (mt (hAdjIff 1).1 h1)).trans
        (hSRG.of_not_adj (hDiagNe 2 (by decide)) (mt (hAdjIff 2).1 h2)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 2, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({3} : Finset (Fin 4)), ∑ j ∈ ({3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({3} : Finset (Fin 4)), ∑ j ∈ ({3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqEmpty : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hEqEmpty] at hNe
    exact Finset.not_nonempty_empty hNe

/-- Exact 4-cycle count `|{(u, v) ∈ 𝔛_2(z) × 𝔛_2(w) : c(u, v) = b}| = ∑_{m : Fin 4} p^c_{2, m} p^m_{b, 2}`
in `H_p(3, 4)` whenever `c(z, w) = c`. -/
private lemma bilinear3x4_four_cycle_count {p : ℕ} [Fact (Nat.Prime p)]
    (z w : Bilinear3x4Vertex p) (b : Fin 4) :
    let cfg := bilinear3x4HomogeneousConfig p
    (((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter (fun uv => cfg.color uv.1 uv.2 = b)).card : ℕ) =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m b 2 := by
  intro cfg
  let c := cfg.color z w
  let S := (cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter (fun uv => cfg.color uv.1 uv.2 = b)
  have hSymmColor : ∀ x y : Bilinear3x4Vertex p, cfg.color x y = cfg.color y x := by
    intro x y
    change matRank3x4 (y - x) = matRank3x4 (x - y)
    rw [← matRank3x4_neg (x - y), neg_sub]
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := S) (t := (Finset.univ : Finset (Fin 4))) (g := fun uv => cfg.color uv.1 w)
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
  rw [← hPart]
  refine Finset.sum_congr rfl fun m _ => ?_
  let U_m := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
    (fun u => cfg.color z u = 2 ∧ cfg.color u w = m)
  have hCardUm : U_m.card = cfg.p c 2 m := cfg.coherent 2 m rfl
  have hFibV : ∀ u ∈ U_m,
      ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
        (fun v => cfg.color u v = b ∧ cfg.color v w = 2)).card = cfg.p m b 2 := by
    intro u hu
    exact cfg.coherent b 2 (Finset.mem_filter.1 hu).2.2
  have hBij : (S.filter (fun uv => cfg.color uv.1 w = m)).card =
      (U_m.sigma fun u => (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
        (fun v => cfg.color u v = b ∧ cfg.color v w = 2)).card := by
    refine Finset.card_bij (fun uv _ => ⟨uv.1, uv.2⟩) ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      rcases Finset.mem_filter.1 huv with ⟨hS, huw⟩
      rcases Finset.mem_filter.1 hS with ⟨hProd, huv_b⟩
      rcases Finset.mem_product.1 hProd with ⟨hu2, hv2⟩
      have hzu : cfg.color z u = 2 := (Finset.mem_filter.1 hu2).2
      have hvw : cfg.color v w = 2 := by
        rw [hSymmColor v w]; exact (Finset.mem_filter.1 hv2).2
      exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzu, huw⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, huv_b, hvw⟩⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
      exact Prod.ext (congrArg Sigma.fst hEq) (congrArg Sigma.snd hEq)
    · rintro ⟨u, v⟩ huv
      rcases Finset.mem_sigma.1 huv with ⟨hu, hv⟩
      rcases (Finset.mem_filter.1 hu).2 with ⟨hzu, huw⟩
      rcases (Finset.mem_filter.1 hv).2 with ⟨huv_b, hvw⟩
      have hwu : cfg.color w v = 2 := by rw [hSymmColor w v]; exact hvw
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzu⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hwu⟩⟩, huv_b⟩, huw⟩, rfl⟩
  rw [hBij, Finset.card_sigma, Finset.sum_congr rfl hFibV, Finset.sum_const,
    smul_eq_mul, hCardUm]

private lemma bilinear3x4_mu2_poly_bound {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    7 * ((cfg.valency 2 : ℝ) ^ 2) ≤ 8 * ((p : ℝ) ^ 12) * (cfg.p 3 2 2 : ℝ) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  suffices 7 * ((cfg.p 0 2 2 : ℤ) ^ 2) ≤ 8 * (qz ^ 12) * (cfg.p 3 2 2 : ℤ) by
    have hR : 7 * ((cfg.p 0 2 2 : ℝ) ^ 2) ≤ 8 * ((qz : ℝ) ^ 12) * (cfg.p 3 2 2 : ℝ) := by
      exact_mod_cast this
    exact hR
  have h022 : (cfg.p 0 2 2 : ℤ) = bilinear3x4ParamZ qz 0 2 2 := bilinear3x4_p_eq 0 2 2
  have h322 : (cfg.p 3 2 2 : ℤ) = bilinear3x4ParamZ qz 3 2 2 := bilinear3x4_p_eq 3 2 2
  rw [h022, h322]
  suffices 0 ≤ 8 * (qz ^ 12) * bilinear3x4ParamZ qz 3 2 2 -
      7 * ((bilinear3x4ParamZ qz 0 2 2) ^ 2) by omega
  simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_four_cycle_cnt1_le {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {z w : Bilinear3x4Vertex p} (hzw : z ≠ w) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℝ) ≤ 7 * ((p : ℝ) ^ 14) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hc_ne0 : cfg.color z w ≠ 0 := fun h0 => hzw ((cfg.color_diag_iff z w).1 h0)
  have hEqNat : ((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m 1 2 :=
    bilinear3x4_four_cycle_count z w 1
  suffices ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℤ) ≤ 7 * (qz ^ 14) by
    have hR : ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
        (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℝ) ≤ 7 * ((qz : ℝ) ^ 14) := by
      exact_mod_cast this
    simpa [qz] using hR
  rw [hEqNat]; push_cast
  have hPZ : ∀ a i j : Fin 4, (cfg.p a i j : ℤ) = bilinear3x4ParamZ qz a i j :=
    fun a i j => bilinear3x4_p_eq a i j
  simp_rw [hPZ]
  suffices 0 ≤ 7 * (qz ^ 14) -
      ∑ m : Fin 4, bilinear3x4ParamZ qz (cfg.color z w) 2 m * bilinear3x4ParamZ qz m 1 2 by omega
  generalize hcw : cfg.color z w = c at hc_ne0 ⊢
  fin_cases c
  · exact False.elim (hc_ne0 rfl)
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_four_cycle_cnt2_le {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {z w : Bilinear3x4Vertex p} (hzw : z ≠ w) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℝ) ≤ 7 * ((p : ℝ) ^ 18) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hc_ne0 : cfg.color z w ≠ 0 := fun h0 => hzw ((cfg.color_diag_iff z w).1 h0)
  have hEqNat : ((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m 2 2 :=
    bilinear3x4_four_cycle_count z w 2
  suffices ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℤ) ≤ 7 * (qz ^ 18) by
    have hR : ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
        (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℝ) ≤ 7 * ((qz : ℝ) ^ 18) := by
      exact_mod_cast this
    simpa [qz] using hR
  rw [hEqNat]; push_cast
  have hPZ : ∀ a i j : Fin 4, (cfg.p a i j : ℤ) = bilinear3x4ParamZ qz a i j :=
    fun a i j => bilinear3x4_p_eq a i j
  simp_rw [hPZ]
  suffices 0 ≤ 7 * (qz ^ 18) -
      ∑ m : Fin 4, bilinear3x4ParamZ qz (cfg.color z w) 2 m * bilinear3x4ParamZ qz m 2 2 by omega
  generalize hcw : cfg.color z w = c at hc_ne0 ⊢
  fin_cases c
  · exact False.elim (hc_ne0 rfl)
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_degree_and_overlap_bounds
    {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    let q : ℝ := (p : ℝ)
    cfg.p 2 2 2 ≤ cfg.p 1 2 2 ∧
    cfg.p 3 2 2 ≤ cfg.p 1 2 2 ∧
    2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) ≤ p ^ 12 ∧
    cfg.p 0 1 1 + cfg.p 0 2 2 ≤ 256 * cfg.p 0 2 2 ∧
    2 * cfg.p 1 2 2 + 2 ≤ cfg.p 0 2 2 ∧
    q ^ 10 ≤ (cfg.p 0 2 2 : ℝ) ∧
    2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * (q ^ 10) ∧
    2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * (q ^ 6) ∧
    (0 : ℝ) < (cfg.p 3 2 2 : ℝ) ∧
    (q - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) ∧
    3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * q * (cfg.p 3 2 2 : ℝ) ∧
    (cfg.p 2 2 2 : ℝ) ≤ 2 * (cfg.p 3 2 2 : ℝ) := by
  intro cfg q
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hPZ : ∀ c i j : Fin 4, (cfg.p c i j : ℤ) = bilinear3x4ParamZ qz c i j :=
    fun c i j => bilinear3x4_p_eq c i j
  have h1 : cfg.p 2 2 2 ≤ cfg.p 1 2 2 := by
    suffices (cfg.p 2 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 2 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - bilinear3x4ParamZ qz 2 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h2 : cfg.p 3 2 2 ≤ cfg.p 1 2 2 := by
    suffices (cfg.p 3 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 3 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - bilinear3x4ParamZ qz 3 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h3 : 2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) ≤ p ^ 12 := by
    suffices ((2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) : ℕ) : ℤ) ≤ ((p ^ 12 : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast; rw [hPZ 0 1 1, hPZ 0 2 2]
    suffices 0 ≤ qz ^ 12 -
        2 * (1 + (bilinear3x4ParamZ qz 0 1 1 + bilinear3x4ParamZ qz 0 2 2)) by
      dsimp [qz] at *; omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h4 : cfg.p 0 1 1 + cfg.p 0 2 2 ≤ 256 * cfg.p 0 2 2 := by
    suffices ((cfg.p 0 1 1 + cfg.p 0 2 2 : ℕ) : ℤ) ≤ ((256 * cfg.p 0 2 2 : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast; rw [hPZ 0 1 1, hPZ 0 2 2]
    suffices 0 ≤ 256 * bilinear3x4ParamZ qz 0 2 2 -
        (bilinear3x4ParamZ qz 0 1 1 + bilinear3x4ParamZ qz 0 2 2) by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h5 : 2 * cfg.p 1 2 2 + 2 ≤ cfg.p 0 2 2 := by
    suffices ((2 * cfg.p 1 2 2 + 2 : ℕ) : ℤ) ≤ (cfg.p 0 2 2 : ℤ) by exact_mod_cast this
    push_cast; rw [hPZ 1 2 2, hPZ 0 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 0 2 2 - (2 * bilinear3x4ParamZ qz 1 2 2 + 2) by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h6 : q ^ 10 ≤ (cfg.p 0 2 2 : ℝ) := by
    suffices qz ^ 10 ≤ (cfg.p 0 2 2 : ℤ) by
      have hR : (qz : ℝ) ^ 10 ≤ (cfg.p 0 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 0 2 2 - qz ^ 10 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h7 : 2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * (q ^ 10) := by
    suffices 2 * (cfg.p 0 2 2 : ℤ) ≤ 3 * (qz ^ 10) by
      have hR : 2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * ((qz : ℝ) ^ 10) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 2 2]
    suffices 0 ≤ 3 * (qz ^ 10) - 2 * bilinear3x4ParamZ qz 0 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h8 : 2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * (q ^ 6) := by
    suffices 2 * (cfg.p 0 1 1 : ℤ) ≤ 3 * (qz ^ 6) by
      have hR : 2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * ((qz : ℝ) ^ 6) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 1 1]
    suffices 0 ≤ 3 * (qz ^ 6) - 2 * bilinear3x4ParamZ qz 0 1 1 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h9 : (0 : ℝ) < (cfg.p 3 2 2 : ℝ) := by
    suffices (0 : ℤ) < (cfg.p 3 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 3 2 2]
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h10 : (q - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) := by
    suffices (qz - 1) * (cfg.p 3 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by
      have hR : ((qz : ℝ) - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 3 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - (qz - 1) * bilinear3x4ParamZ qz 3 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h11 : 3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * q * (cfg.p 3 2 2 : ℝ) := by
    suffices 3 * (cfg.p 1 2 2 : ℤ) ≤ 4 * qz * (cfg.p 3 2 2 : ℤ) by
      have hR : 3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * (qz : ℝ) * (cfg.p 3 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 1 2 2, hPZ 3 2 2]
    suffices 0 ≤ 4 * qz * bilinear3x4ParamZ qz 3 2 2 - 3 * bilinear3x4ParamZ qz 1 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h12 : (cfg.p 2 2 2 : ℝ) ≤ 2 * (cfg.p 3 2 2 : ℝ) := by
    suffices (cfg.p 2 2 2 : ℤ) ≤ 2 * (cfg.p 3 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 2 2 2, hPZ 3 2 2]
    suffices 0 ≤ 2 * bilinear3x4ParamZ qz 3 2 2 - bilinear3x4ParamZ qz 2 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Every prime `p ≥ 3` makes `H_p(3, 4)` satisfy all hypotheses of
`coherentConfig_multicolor_averaging_splitting` at `(domColor = 3, k = 2, h = 6, A₀ = 256)`,
with diverging correlation ratio `r_2 = Λ_2 / μ_2 ≥ p - 1`. -/
theorem bilinear3x4Rank4PCC_satisfies_averaging_hypotheses_proof
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    let n : ℝ := (Fintype.card (Bilinear3x4Vertex p) : ℝ)
    let pk : ℝ := (cfg.valency 2 : ℝ) / n
    let rk : ℝ := (nondomMaxOverlap cfg 3 2 : ℝ) / (cfg.p 3 2 2 : ℝ)
    2 * (1 + cfg.nondomDeg 3) ≤ Fintype.card (Bilinear3x4Vertex p) ∧
    cfg.nondomDeg 3 ≤ 256 * cfg.valency 2 ∧
    2 * maxInOverlap cfg 2 + 2 ≤ cfg.valency 2 ∧
    (7 : ℝ) / 8 * ((cfg.valency 2 : ℝ) * pk) ≤ (cfg.p 3 2 2 : ℝ) ∧
    1 / (256 : ℝ) ≤ n * (pk ^ 6) ∧
    ((n * (pk ^ 6)) ^ 4) ≤ ((256 : ℝ) ^ 2) + rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) ∧
    multiColorWeightedCorr cfg 3 2 6 ≤ (256 : ℝ) * rk ∧
    pk * (rk ^ 2) ≤ (256 : ℝ) ∧
    (∀ z w : Bilinear3x4Vertex p, z ≠ w →
      multiColorWeightedWalk cfg 3 2 6 z w ≤ (256 : ℝ) * (pk * rk)) ∧
    ((p : ℝ) - 1 ≤ rk) := by
  dsimp only
  have hq_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hq_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hCardV : Fintype.card (Bilinear3x4Vertex p) = p ^ 12 := card_bilinear3x4Vertex
  have hCardVR : (Fintype.card (Bilinear3x4Vertex p) : ℝ) = (p : ℝ) ^ 12 := by
    rw [hCardV]; push_cast; rfl
  have hNondom : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomColors 3 =
      ({1, 2} : Finset (Fin 4)) := by
    ext x
    change x ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 3 ↔
      x ∈ ({1, 2} : Finset (Fin 4))
    fin_cases x <;> decide
  have hVal : ∀ b : Fin 4,
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency b =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 b b := fun _ => rfl
  have hNondomDeg : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 1 1 +
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 2 2 := by
    simp [HomogeneousCoherentConfig.nondomDeg, hNondom, hVal]
  rcases bilinear3x4_degree_and_overlap_bounds hp3 with
    ⟨hP122_ge_222, hP122_ge_322, hDom0, hBal0, hSep0,
      hk2_lb, hk2_ub, hk1_ub, hμ2_pos, hr2_lb_poly, hr2_ub_poly, h222_ub_poly⟩
  have hμk_poly := bilinear3x4_mu2_poly_bound hp3
  have hMaxNondom :
      nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 := by
    dsimp [nondomMaxOverlap]
    rw [hNondom]
    simp only [Finset.sup_insert, Finset.sup_singleton]
    exact sup_of_le_left hP122_ge_222
  have hMaxIn :
      maxInOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 2 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 := by
    have hErase0 : ((Finset.univ : Finset (Fin 4)).erase
        (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.diagColor) = {1, 2, 3} := by
      ext x
      change x ∈ (Finset.univ : Finset (Fin 4)).erase 0 ↔ x ∈ ({1, 2, 3} : Finset (Fin 4))
      fin_cases x <;> decide
    dsimp [maxInOverlap]
    rw [hErase0]
    simp only [Finset.sup_insert, Finset.sup_singleton]
    exact sup_of_le_left (sup_le hP122_ge_222 hP122_ge_322)
  have hDom : 2 * (1 + (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3) ≤
      Fintype.card (Bilinear3x4Vertex p) := by
    rw [hCardV, hNondomDeg]; exact hDom0
  have hBalK : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3 ≤
      256 * (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 := by
    rw [hNondomDeg, hVal 2]; exact hBal0
  have hSep : 2 * maxInOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 2 + 2 ≤
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 := by
    rw [hMaxIn, hVal 2]; exact hSep0
  let n : ℝ := (Fintype.card (Bilinear3x4Vertex p) : ℝ)
  let pk : ℝ := ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) / n
  let rk : ℝ := (nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 : ℝ) /
    ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)
  have hn_eq : n = (p : ℝ) ^ 12 := hCardVR
  have hk2_lb' : (p : ℝ) ^ 10 ≤
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) := hk2_lb
  have hk2_ub' : 2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ≤
      3 * ((p : ℝ) ^ 10) := hk2_ub
  have hk1_ub' : 2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) ≤
      3 * ((p : ℝ) ^ 6) := hk1_ub
  have hk2_pos : (0 : ℝ) <
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) :=
    lt_of_lt_of_le (by positivity) hk2_lb'
  have hpk_lb : 1 / ((p : ℝ) ^ 2) ≤ pk := by
    dsimp [pk]; rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * ((p : ℝ) ^ 12) = ((p : ℝ) ^ 10) * ((p : ℝ) ^ 2) := by ring
      _ ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * ((p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hk2_lb' (by positivity)
  have hpk_ub : pk ≤ (3 / 2 : ℝ) / ((p : ℝ) ^ 2) := by
    dsimp [pk]; rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * ((p : ℝ) ^ 2)
        = (2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
          (((p : ℝ) ^ 2) / 2) := by ring
      _ ≤ (3 * ((p : ℝ) ^ 10)) * (((p : ℝ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hk2_ub' (by positivity)
      _ = (3 / 2 : ℝ) * ((p : ℝ) ^ 12) := by ring
  have hrk_eq : rk = ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by
    dsimp [rk]; rw [hMaxNondom]
  have hrk_lb : (p : ℝ) - 1 ≤ rk := by
    rw [hrk_eq, le_div_iff₀ hμ2_pos]
    exact hr2_lb_poly
  have hrk_ge2 : (2 : ℝ) ≤ rk := by linarith [hq_ge3, hrk_lb]
  have hrk_nonneg : (0 : ℝ) ≤ rk := by linarith
  have hrk_ub : rk ≤ (4 / 3 : ℝ) * (p : ℝ) := by
    rw [hrk_eq, div_le_iff₀ hμ2_pos]
    linarith [hr2_ub_poly]
  have hr222_ub : ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hμ2_pos]
    exact h222_ub_poly
  have hr222_nn : (0 : ℝ) ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by positivity
  have hμk_lb : (7 : ℝ) / 8 *
      (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * pk) ≤
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by
    dsimp [pk]; rw [hn_eq]
    have hq12_pos : (0 : ℝ) < 8 * ((p : ℝ) ^ 12) := by positivity
    rw [show (7 : ℝ) / 8 *
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) *
          (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) / ((p : ℝ) ^ 12))) =
        (7 * (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2)) /
          (8 * ((p : ℝ) ^ 12)) by ring]
    exact (div_le_iff₀ hq12_pos).2 (by linarith [hμk_poly])
  have hWinLB : 1 / (256 : ℝ) ≤ n * (pk ^ 6) := by
    have hPow : (1 / ((p : ℝ) ^ 2)) ^ 6 ≤ pk ^ 6 := pow_le_pow_left₀ (by positivity) hpk_lb 6
    have h1 : (1 : ℝ) ≤ n * (pk ^ 6) := by
      rw [hn_eq]
      calc
        (1 : ℝ) = ((p : ℝ) ^ 12) * ((1 / ((p : ℝ) ^ 2)) ^ 6) := by field_simp
        _ ≤ ((p : ℝ) ^ 12) * (pk ^ 6) := mul_le_mul_of_nonneg_left hPow (by positivity)
    linarith
  have hWinUB : ((n * (pk ^ 6)) ^ 4) ≤
      ((256 : ℝ) ^ 2) + rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) := by
    have hpk_nn : (0 : ℝ) ≤ pk := le_trans (by positivity) hpk_lb
    have hPow : pk ^ 6 ≤ ((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) ^ 6 := pow_le_pow_left₀ hpk_nn hpk_ub 6
    have hWin_le : n * (pk ^ 6) ≤ (3 / 2 : ℝ) ^ 6 := by
      rw [hn_eq]
      calc
        ((p : ℝ) ^ 12) * (pk ^ 6) ≤ ((p : ℝ) ^ 12) * (((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) ^ 6) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
        _ = (3 / 2 : ℝ) ^ 6 := by field_simp
    have hWin_nn : (0 : ℝ) ≤ n * (pk ^ 6) := by positivity
    have h4 : (n * (pk ^ 6)) ^ 4 ≤ ((3 / 2 : ℝ) ^ 6) ^ 4 :=
      pow_le_pow_left₀ hWin_nn hWin_le 4
    have hNum : ((3 / 2 : ℝ) ^ 6) ^ 4 ≤ (256 : ℝ) ^ 2 := by norm_num
    have hExtra : (0 : ℝ) ≤ rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) := by positivity
    linarith
  have hPhi : multiColorWeightedCorr (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 6 ≤
      (256 : ℝ) * rk := by
    dsimp [multiColorWeightedCorr]
    rw [hNondom]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.sum_singleton]
    rw [← hrk_eq]
    have hk12_ub : ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ≤
        (3 / 2 : ℝ) / ((p : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ hk2_pos (by positivity)]
      calc
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) * ((p : ℝ) ^ 4)
          = (2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ)) *
            (((p : ℝ) ^ 4) / 2) := by ring
        _ ≤ (3 * ((p : ℝ) ^ 6)) * (((p : ℝ) ^ 4) / 2) :=
            mul_le_mul_of_nonneg_right hk1_ub' (by positivity)
        _ = (3 / 2 : ℝ) * ((p : ℝ) ^ 10) := by ring
        _ ≤ (3 / 2 : ℝ) * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hk2_lb' (by norm_num)
    have hrk4 : rk ^ 4 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 4 := pow_le_pow_left₀ hrk_nonneg hrk_ub 4
    have hTerm1 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) * (rk ^ 5) ≤
        5 * rk := by
      calc
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) * (rk ^ 5)
          = ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
              ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
              (rk ^ 4)) * rk := by ring
        _ ≤ (((3 / 2 : ℝ) / ((p : ℝ) ^ 4)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 4)) * rk := by
            refine mul_le_mul_of_nonneg_right ?_ hrk_nonneg
            exact mul_le_mul hk12_ub hrk4 (by positivity) (by positivity)
        _ = (128 / 27 : ℝ) * rk := by field_simp; ring
        _ ≤ 5 * rk := mul_le_mul_of_nonneg_right (by norm_num) hrk_nonneg
    have hTerm2 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) ≤ 16 * rk := by
      rw [div_self (ne_of_gt hk2_pos), one_mul]
      have hPow5 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 :=
        pow_le_pow_left₀ hr222_nn hr222_ub 5
      linarith [hPow5, hrk_ge2]
    linarith
  have hPR2 : pk * (rk ^ 2) ≤ (256 : ℝ) := by
    have hrk2 : rk ^ 2 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 2 := pow_le_pow_left₀ hrk_nonneg hrk_ub 2
    calc
      pk * (rk ^ 2) ≤ ((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 2) :=
        mul_le_mul hpk_ub hrk2 (by positivity) (by positivity)
      _ = (8 / 3 : ℝ) := by field_simp; ring
      _ ≤ 256 := by norm_num
  have hWalkOff : ∀ z w : Bilinear3x4Vertex p, z ≠ w →
      multiColorWeightedWalk (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 6 z w ≤
      (256 : ℝ) * (pk * rk) := by
    intro z w hzw
    dsimp [multiColorWeightedWalk]
    rw [hNondom]
    let base := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.fiber z 2 ×ˢ
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.fiber w 2
    let F1 := base.filter
      (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 = 1)
    let F2 := base.filter
      (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 = 2)
    have hUnion : base.filter
        (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 ∈
          ({1, 2} : Finset (Fin 4))) = F1 ∪ F2 := by
      ext uv
      simp only [F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨hp, hc⟩ => hc.elim (fun h1 => Or.inl ⟨hp, h1⟩) (fun h2 => Or.inr ⟨hp, h2⟩),
        fun h => h.elim (fun ⟨hp, h1⟩ => ⟨hp, Or.inl h1⟩) (fun ⟨hp, h2⟩ => ⟨hp, Or.inr h2⟩)⟩
    have hDisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro uv h1 h2
      have hc1 := (Finset.mem_filter.1 h1).2
      have hc2 := (Finset.mem_filter.1 h2).2
      rw [hc1] at hc2
      exact absurd hc2 (by decide)
    rw [hUnion, Finset.sum_union hDisj]
    have hS1 : (∑ uv ∈ F1,
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) =
        (F1.card : ℝ) * (rk ^ 5) := by
      have hCongr : ∀ uv ∈ F1,
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) = rk ^ 5 := by
        intro uv huv
        rw [(Finset.mem_filter.1 huv).2, hrk_eq]
      rw [Finset.sum_congr rfl hCongr, Finset.sum_const, nsmul_eq_mul]
    have hS2 : (∑ uv ∈ F2,
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) =
        (F2.card : ℝ) *
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) := by
      have hCongr : ∀ uv ∈ F2,
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) =
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) := by
        intro uv huv
        rw [(Finset.mem_filter.1 huv).2]
      rw [Finset.sum_congr rfl hCongr, Finset.sum_const, nsmul_eq_mul]
    rw [hS1, hS2]
    have hCnt1 : (F1.card : ℝ) ≤ 7 * ((p : ℝ) ^ 14) := bilinear3x4_four_cycle_cnt1_le hp3 hzw
    have hCnt2 : (F2.card : ℝ) ≤ 7 * ((p : ℝ) ^ 18) := bilinear3x4_four_cycle_cnt2_le hp3 hzw
    have hrk4 : rk ^ 4 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 4 := pow_le_pow_left₀ hrk_nonneg hrk_ub 4
    have hPow5 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 :=
      pow_le_pow_left₀ hr222_nn hr222_ub 5
    have hk2_sq : (p : ℝ) ^ 20 ≤
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2 := by
      calc
        (p : ℝ) ^ 20 = ((p : ℝ) ^ 10) ^ 2 := by ring
        _ ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk2_lb' 2
    have hNum1 : (F1.card : ℝ) * (rk ^ 5) ≤ 23 * ((p : ℝ) ^ 18) * rk := by
      calc
        (F1.card : ℝ) * (rk ^ 5) = ((F1.card : ℝ) * (rk ^ 4)) * rk := by ring
        _ ≤ ((7 * ((p : ℝ) ^ 14)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 4)) * rk := by
            refine mul_le_mul_of_nonneg_right ?_ hrk_nonneg
            exact mul_le_mul hCnt1 hrk4 (by positivity) (by positivity)
        _ = (1792 / 81 : ℝ) * ((p : ℝ) ^ 18) * rk := by ring
        _ ≤ 23 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (1792 / 81 : ℝ) ≤ 23) (by positivity))
              hrk_nonneg
    have hNum2 : (F2.card : ℝ) *
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) ≤
        112 * ((p : ℝ) ^ 18) * rk := by
      calc
        (F2.card : ℝ) *
            ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
              ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)
          ≤ (7 * ((p : ℝ) ^ 18)) * ((2 : ℝ) ^ 5) :=
            mul_le_mul hCnt2 hPow5 (by positivity) (by positivity)
        _ = 112 * ((p : ℝ) ^ 18) * 2 := by ring
        _ ≤ 112 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_left hrk_ge2 (by positivity)
    have hDiv : ((F1.card : ℝ) * (rk ^ 5) +
        (F2.card : ℝ) *
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) /
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2) ≤
        256 * ((1 / ((p : ℝ) ^ 2)) * rk) := by
      rw [div_le_iff₀ (by positivity)]
      calc
        (F1.card : ℝ) * (rk ^ 5) +
            (F2.card : ℝ) *
              ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
                ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)
          ≤ 135 * ((p : ℝ) ^ 18) * rk := by linarith [hNum1, hNum2]
        _ ≤ 256 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (135 : ℝ) ≤ 256) (by positivity))
              hrk_nonneg
        _ = (256 * ((1 / ((p : ℝ) ^ 2)) * rk)) * ((p : ℝ) ^ 20) := by field_simp
        _ ≤ (256 * ((1 / ((p : ℝ) ^ 2)) * rk)) *
            (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk2_sq (by positivity)
    exact hDiv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpk_lb hrk_nonneg) (by norm_num))
  exact ⟨hDom, hBalK, hSep, hμk_lb, hWinLB, hWinUB, hPhi, hPR2, hWalkOff, hrk_lb⟩

/-- **Logarithmic `1-WL` splitting of the non-SRG rank-4 bilinear forms scheme `H_p(3, 4)`**:
for every prime `p ≥ 3`, `coherentConfig_multicolor_averaging_splitting` at `(h = 6, A₀ = 256)`
completely splits `bilinear3x4Rank4PCC p` into singletons using at most
`averagingPinBound 6 256 (p ^ 12) = O(log |V|)` individualizations. -/
theorem bilinear3x4Rank4PCC_logarithmic_splitting_proof
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∃ pins : List (Bilinear3x4Vertex p),
      pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
      IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins) := by
  let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
  have hDomNe : (3 : Fin 4) ≠ cfg.diagColor := by
    change (3 : Fin 4) ≠ 0; decide
  have hkMem : (2 : Fin 4) ∈ cfg.nondomColors 3 := by
    change (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 3; decide
  rcases bilinear3x4Rank4PCC_satisfies_averaging_hypotheses_proof p hp3 with
    ⟨hDom, hBalK, hSep, hμk_lb, hWinLB, hWinUB, hPhi, hPR2, hWalkOff, _⟩
  rcases coherentConfig_multicolor_averaging_splitting_proof cfg
    (domColor := 3) (k := 2) (h := 6) (A₀ := 256)
    hDomNe rfl hkMem rfl (by decide) (by decide)
    hDom hBalK hSep hμk_lb hWinLB hWinUB hPhi hPR2 hWalkOff with ⟨pins, hLen, hDisc⟩
  rw [card_bilinear3x4Vertex] at hLen
  exact ⟨pins, hLen, hDisc⟩

/-- **Infinite Non-Vacuity & Entry into the Large-Correlation Capped-Averaging Regime**:
for every threshold `M` and correlation ceiling `R`, there exists a prime `p` with `M ≤ p` and
`3 ≤ p` such that no constituent or proper nonempty fusion of `bilinear3x4Rank4PCC p` is an SRG,
the correlation ratio `r_2 = Λ_2 / μ_2` strictly exceeds `max R (((256 + 2) * 2^6)^40)` (entering
the large-correlation capped-averaging branch rather than the bounded-correlation fallback), and
`cfgWlColor` discretely splits `bilinear3x4Rank4PCC p` within `averagingPinBound 6 256 (p ^ 12)`
individualizations (where `card_bilinear3x4Vertex` and
`bilinear3x4Rank4PCC_satisfies_averaging_hypotheses_proof` separately establish `|V| = p ^ 12` and the
`(h = 6, A₀ = 256)` averaging hypotheses). -/
theorem bilinear3x4Rank4PCC_enters_averaging_regime_proof (M : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)),
      M ≤ p ∧
      3 ≤ p ∧
      (∀ (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S),
        S.Nonempty → S ≠ ({1, 2, 3} : Finset (Fin 4)) →
        ∀ n k ℓ μ : ℕ, ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ) ∧
      max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) <
        ((nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ∧
      (∃ pins : List (Bilinear3x4Vertex p),
        pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
        IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins)) := by
  let B : ℕ := max (max M 3) (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2)
  rcases Nat.exists_infinite_primes B with ⟨p, hpB, hpPrime⟩
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hMB : M ≤ B := le_trans (le_max_left M 3) (le_max_left _ _)
  have h3B : 3 ≤ B := le_trans (le_max_right M 3) (le_max_left _ _)
  have hCeilB : Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2 ≤ B :=
    le_max_right _ _
  have hMp : M ≤ p := le_trans hMB hpB
  have h3p : 3 ≤ p := le_trans h3B hpB
  have hCeilP : Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2 ≤ p :=
    le_trans hCeilB hpB
  have hrk_lb := (bilinear3x4Rank4PCC_satisfies_averaging_hypotheses_proof p h3p).2.2.2.2.2.2.2.2.2
  have hMaxLt : max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) < (p : ℝ) - 1 := by
    have hLeCeil : max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) ≤
        (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) : ℝ) := Nat.le_ceil _
    have hCeilPR : (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) : ℝ) + 2 ≤ (p : ℝ) := by
      exact_mod_cast hCeilP
    linarith
  exact ⟨p, inferInstance, hMp, h3p,
    fun S h0 hNe hProp n k ℓ μ => bilinear3x4Rank4PCC_fusion_not_srg_proof p S h0 hNe hProp n k ℓ μ,
    lt_of_lt_of_le hMaxLt hrk_lb,
    bilinear3x4Rank4PCC_logarithmic_splitting_proof p h3p⟩

end TruthMines.Results.NonGeometricConfigSplitting
