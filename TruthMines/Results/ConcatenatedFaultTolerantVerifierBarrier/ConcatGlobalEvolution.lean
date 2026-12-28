module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatStageProofs

/-!
# Full Multi-Level Single-Block and Global `2^D`-Wire Noiseless Circuit Evolution

Combines the level-transition theorems of `ConcatStageProofs.lean` (`shorEncLevel` and
`shorDecLevel`) with `branchRootHadamardLayer`, `magicWitnessCouplingLayer`, `concatRepCopyLayer`,
`maj3TreeLayer`, and `tileConcatBlocks` product-state lifting to prove:
1. Exact term count `abnTermCount = a D + D * 2^(D - 1)` for `ftConcatVerifierLayersL`;
2. Full `L`-level single-block forward encoding (`0 .. 6L + 1`), magic-witness coupling
   (`6L + 2 .. 6L + 3` on `YES` magic eigenstates and `NO` arbitrary witnesses), and coherent
   decoding (`6L + 4 .. D`) onto `localConcatAccIdx` and `localConcatRepIdx`; and
3. Global `2^D`-wire Clause-1 prefix preparation and populated-witness suffix decoding for
   `ftConcatVerifierLayersL`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. `abnTermCount` and `abnCircuitRangeApply` Composition Helpers -/

theorem length_of_isWirePartitionLayer {m : ℕ} {L : List (ABNTwoQubitGate m)}
    (hL : IsWirePartitionLayer L) :
    2 * L.length = m := by
  have hsum : (∑ w : Fin m, (L.filter fun g => w = g.j₁ ∨ w = g.j₂).length) = m := by
    simp_rw [hL.2]; simp
  have hdouble : ∀ G : List (ABNTwoQubitGate m),
      (∑ w : Fin m, (G.filter fun h => w = h.j₁ ∨ w = h.j₂).length) = 2 * G.length := by
    intro G
    induction G with
    | nil => simp
    | cons g gs ih =>
        have hpt : ∀ w : Fin m,
            ((g :: gs).filter fun h => w = h.j₁ ∨ w = h.j₂).length =
              (if w = g.j₁ ∨ w = g.j₂ then 1 else 0) +
                (gs.filter fun h => w = h.j₁ ∨ w = h.j₂).length := by
          intro w
          rw [List.filter_cons]
          by_cases hw : w = g.j₁ ∨ w = g.j₂
          · rw [decide_eq_true hw]; simp [hw]; omega
          · rw [decide_eq_false hw]; simp [hw]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, ih]
        have hpair : (∑ w : Fin m, if w = g.j₁ ∨ w = g.j₂ then 1 else 0) = 2 := by
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter fun w : Fin m => w = g.j₁ ∨ w = g.j₂) = {g.j₁, g.j₂} := by
            ext w; simp
          rw [hf, Finset.sum_pair g.hne]
        rw [hpair, List.length_cons]; omega
  exact (hdouble L).symm.trans hsum

theorem abnTermCount_ftConcatVerifierLayersL {D L : ℕ} (hD : 0 < D)
    (hqD : ftConcatBlockExp L ≤ D) (inst : Bool) :
    abnTermCount (ftConcatAncCount D L) (ftConcatVerifierLayersL inst D L) =
      ftConcatAncCount D L + D * 2 ^ (D - 1) := by
  unfold abnTermCount
  have hlt := (ftConcatAncCount_lt_two_pow hqD).le
  have hlen : ∀ ℓ : Fin D, (ftConcatVerifierLayersL inst D L ℓ).length = 2 ^ (D - 1) := by
    intro ℓ
    have h2 := length_of_isWirePartitionLayer
      (isWirePartitionLayer_ftConcatVerifierLayersL inst D L ℓ)
    have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hD, Nat.pow_succ, Nat.mul_comm]
    omega
  simp [Nat.min_eq_left hlt, hlen]

theorem abnCircuitRangeApply_add {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n)) (s len₁ len₂ : ℕ) (ξ : ABNOut n → ℂ) :
    abnCircuitRangeApply layers s (len₁ + len₂) ξ =
      abnCircuitRangeApply layers (s + len₁) len₂
        (abnCircuitRangeApply layers s len₁ ξ) := by
  induction len₂ with
  | zero => simp [abnCircuitRangeApply]
  | succ len₂ ih =>
      rw [← Nat.add_assoc, abnCircuitRangeApply.eq_2, abnCircuitRangeApply.eq_2, ih]
      have hadd : s + (len₁ + len₂) = (s + len₁) + len₂ := by omega
      by_cases hlt : s + (len₁ + len₂) < D
      · have hlt' : (s + len₁) + len₂ < D := hadd ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte]
        have hfin : (⟨s + (len₁ + len₂), hlt⟩ : Fin D) = ⟨(s + len₁) + len₂, hlt'⟩ :=
          Fin.ext hadd
        rw [hfin]
      · have hlt' : ¬ ((s + len₁) + len₂ < D) := hadd ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte]

theorem abnCircuitRangeApply_one {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n)) {s : ℕ} (hs : s < D) (ξ : ABNOut n → ℂ) :
    abnCircuitRangeApply layers s 1 ξ = abnLayerUnitary (layers ⟨s, hs⟩) *ᵥ ξ := by
  rw [abnCircuitRangeApply.eq_2]
  dsimp only [abnCircuitRangeApply]
  have hs0 : s + 0 < D := by omega
  simp only [hs0, ↓reduceDIte]
  have hfin : (⟨s + 0, hs0⟩ : Fin D) = ⟨s, hs⟩ := Fin.ext (Nat.add_zero s)
  rw [hfin]

theorem abnCircuitRangeApply_smul {n D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate n)) (s : ℕ) :
    ∀ (len : ℕ) (c : ℂ) (ξ : ABNOut n → ℂ),
      abnCircuitRangeApply layers s len (c • ξ) = c • abnCircuitRangeApply layers s len ξ
  | 0, _, _ => rfl
  | len + 1, c, ξ => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply_smul layers s len c ξ]
      by_cases hlt : s + len < D
      · simp only [hlt, ↓reduceDIte]
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · simp [hlt]

theorem abnCircuitRangeApply_sum {n D : ℕ} {α : Type*}
    (layers : Fin D → List (ABNTwoQubitGate n)) (s : ℕ) :
    ∀ (len : ℕ) (S : Finset α) (f : α → (ABNOut n → ℂ)),
      abnCircuitRangeApply layers s len (∑ a ∈ S, f a) =
        ∑ a ∈ S, abnCircuitRangeApply layers s len (f a)
  | 0, _, _ => rfl
  | len + 1, S, f => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply_sum layers s len S f]
      by_cases hlt : s + len < D
      · simp only [hlt, ↓reduceDIte]
        have hsum : abnLayerUnitary (layers ⟨s + len, hlt⟩) *ᵥ
            (∑ a ∈ S, abnCircuitRangeApply layers s len (f a)) =
          ∑ a ∈ S, abnLayerUnitary (layers ⟨s + len, hlt⟩) *ᵥ
            abnCircuitRangeApply layers s len (f a) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hsum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abnCircuitRangeApply.eq_2]; simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abnCircuitRangeApply.eq_2]; simp [hlt]

theorem abnLayerUnitary_eq_one_of_all_U_eq_one {m : ℕ} :
    ∀ (L : List (ABNTwoQubitGate m)), (∀ g ∈ L, g.U = 1) → abnLayerUnitary L = 1
  | [], _ => rfl
  | g :: gs, hL => by
      unfold abnLayerUnitary
      have hg1 : abnGateUnitary g = 1 := by
        ext x y
        unfold abnGateUnitary
        rw [Matrix.of_apply]
        split_ifs with hc
        · rw [hL g List.mem_cons_self]
          by_cases hxy : x = y
          · subst hxy
            rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
          · have hne_pair : (x g.j₁, x g.j₂) ≠ (y g.j₁, y g.j₂) := by
              intro hp
              apply hxy; funext w
              by_cases h1 : w = g.j₁
              · subst h1; exact (Prod.mk.inj hp).1
              · by_cases h2 : w = g.j₂
                · subst h2; exact (Prod.mk.inj hp).2
                · exact hc w h1 h2
            rw [Matrix.one_apply_ne hne_pair, Matrix.one_apply_ne hxy]
        · have hxy : x ≠ y := fun h => hc (fun w _ _ => by rw [h])
          exact (Matrix.one_apply_ne hxy).symm
      rw [List.map_cons, List.prod_cons, hg1, one_mul]
      exact abnLayerUnitary_eq_one_of_all_U_eq_one gs
        (fun h hh => hL h (List.mem_cons_of_mem g hh))

theorem abnCircuitRangeApply_eq_self_of_all_U_eq_one {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m)) (t₀ : ℕ) :
    ∀ (len : ℕ),
      (∀ (r : ℕ) (hr : t₀ + r < D), ∀ g ∈ layers ⟨t₀ + r, hr⟩, g.U = 1) →
      ∀ ξ : ABNOut m → ℂ, abnCircuitRangeApply layers t₀ len ξ = ξ
  | 0, _, _ => rfl
  | len + 1, h1, ξ => by
      rw [abnCircuitRangeApply.eq_2,
        abnCircuitRangeApply_eq_self_of_all_U_eq_one layers t₀ len (fun r hr => h1 r hr) ξ]
      by_cases hlt : t₀ + len < D
      · simp only [hlt, ↓reduceDIte]
        rw [abnLayerUnitary_eq_one_of_all_U_eq_one _ (h1 len hlt), Matrix.one_mulVec]
      · simp [hlt]

/-! ## 2. Single-Block `branchRootHadamardLayer`, `L`-Level `shorEnc`/`shorDec`, and `repCopy` -/

theorem localBranchRootIdx_val (L : ℕ) (br : Fin (3 ^ L)) :
    (localBranchRootIdx L br).1 = br.1 * 9 ^ L := by
  dsimp [localBranchRootIdx, localConcatDataIdx, finProdFinEquiv]
  ring

/-- Intra-block product-state wire assignment placing `G br` on `localBranchRootIdx L br`,
`qubitKet (w idx)` on `localConcatWitIdx L idx`, and `qubitKet 0` elsewhere. -/
def mkRootProdVec (L : ℕ) (G : Fin (3 ^ L) → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) : Fin (ftConcatM L) → (Fin 2 → ℂ) :=
  fun u =>
    if hu_d : u.1 < 3 ^ L * 9 ^ L then
      if u.1 % 9 ^ L = 0 then
        G ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
      else qubitKet 0
    else if hu_w : ftConcatAncPerBlock L ≤ u.1 then
      qubitKet (w ⟨u.1 - ftConcatAncPerBlock L, by
        have hu := u.2; unfold ftConcatAncPerBlock at hu_w ⊢; omega⟩)
    else qubitKet 0

theorem mkRootProdVec_root (L : ℕ) (G : Fin (3 ^ L) → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) (br : Fin (3 ^ L)) :
    mkRootProdVec L G w (localBranchRootIdx L br) = G br := by
  have hpos : 0 < 9 ^ L := by positivity
  have hval := localBranchRootIdx_val L br
  have hlt : (localBranchRootIdx L br).1 < 3 ^ L * 9 ^ L := by
    rw [hval]; exact Nat.mul_lt_mul_of_pos_right br.2 hpos
  have hmod : (localBranchRootIdx L br).1 % 9 ^ L = 0 := by
    rw [hval]; exact Nat.mul_mod_left br.1 (9 ^ L)
  have hdiv : (localBranchRootIdx L br).1 / 9 ^ L = br.1 := by
    rw [hval]; exact Nat.mul_div_left br.1 hpos
  unfold mkRootProdVec
  simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte]
  congr 1; exact Fin.ext hdiv

theorem mkRootProdVec_ne_root (L : ℕ) (G₁ G₂ : Fin (3 ^ L) → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) {u : Fin (ftConcatM L)}
    (hne : ∀ br : Fin (3 ^ L), u ≠ localBranchRootIdx L br) :
    mkRootProdVec L G₁ w u = mkRootProdVec L G₂ w u := by
  unfold mkRootProdVec
  by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
  · simp only [hu_d, ↓reduceDIte]
    by_cases hmod : u.1 % 9 ^ L = 0
    · exfalso
      let br : Fin (3 ^ L) := ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
      apply hne br
      apply Fin.ext
      rw [localBranchRootIdx_val]
      have hdiv := Nat.div_add_mod u.1 (9 ^ L)
      dsimp [br]
      rw [hmod, Nat.add_zero] at hdiv
      linarith
    · simp [hmod]
  · simp [hu_d]

theorem mkRootProdVec_qubitKet_apply (L : ℕ)
    (β : Fin (3 ^ L) → Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) (u : Fin (ftConcatM L)) :
    mkRootProdVec L (fun br => qubitKet (β br)) w u =
      qubitKet (mkStrideDataWitBits (Nat.zero_add L) (fun br _ => β br) w u) := by
  unfold mkRootProdVec mkStrideDataWitBits
  by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
  · simp only [hu_d, ↓reduceDIte]
    have hmod_red : (u.1 % 9 ^ L) % 9 ^ L = u.1 % 9 ^ L :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
    rw [hmod_red]
    by_cases hmod : u.1 % 9 ^ L = 0
    · simp only [hmod, ↓reduceIte]
    · simp only [hmod, ↓reduceIte]
  · simp only [hu_d, ↓reduceDIte]
    split_ifs <;> rfl

theorem prodQubitVec_mkRootProdVec_qubitKet (L : ℕ)
    (β : Fin (3 ^ L) → Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkRootProdVec L (fun br => qubitKet (β br)) w) =
      abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun br _ => β br) w) := by
  rw [← prodQubitVec_qubitKet]
  congr 1; funext u
  exact mkRootProdVec_qubitKet_apply L β w u

theorem prodQubitVec_mkRootProdVec_pmQubit (L : ℕ)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkRootProdVec L (fun _ => pmQubit z) w) =
      localStridePhaseState (Nat.zero_add L) z w := by
  unfold localStridePhaseState
  let e1 : (Fin (3 ^ L) → Fin 2) ≃ (Fin (3 ^ L) → Qubits (Fin (9 ^ 0))) :=
    { toFun := fun β br _ => β br
      invFun := fun α br => α br ⟨0, Nat.one_pos⟩
      left_inv := fun _ => rfl
      right_inv := fun α => by
        funext br i
        have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have h := i.2; simp at h; omega)
        rw [hi] }
  rw [← Equiv.sum_comp e1]
  funext x
  rw [Finset.sum_apply]
  by_cases hout : ∀ u : Fin (ftConcatM L),
      (∀ br : Fin (3 ^ L), u ≠ localBranchRootIdx L br) →
      x u = mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w u
  · let β₀ : Fin (3 ^ L) → Fin 2 := fun br => x (localBranchRootIdx L br)
    have hx_eq : mkStrideDataWitBits (Nat.zero_add L) (e1 β₀) w = x := by
      funext u
      by_cases hbr : ∃ br : Fin (3 ^ L), u = localBranchRootIdx L br
      · rcases hbr with ⟨br, rfl⟩
        have hpos : 0 < 9 ^ L := by positivity
        have hval := localBranchRootIdx_val L br
        have hlt : (localBranchRootIdx L br).1 < 3 ^ L * 9 ^ L := by
          rw [hval]; exact Nat.mul_lt_mul_of_pos_right br.2 hpos
        have hm : ((localBranchRootIdx L br).1 % 9 ^ L) % 9 ^ L = 0 := by
          rw [hval, Nat.mul_mod_left, Nat.zero_mod]
        have hd : (localBranchRootIdx L br).1 / 9 ^ L = br.1 := by
          rw [hval]; exact Nat.mul_div_left br.1 hpos
        unfold mkStrideDataWitBits
        simp only [hlt, ↓reduceDIte, hm, ↓reduceIte]
        dsimp [e1, β₀]
        congr 2; exact Fin.ext hd
      · push Not at hbr
        rw [hout u hbr]
        unfold mkStrideDataWitBits
        by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
        · simp only [hu_d, ↓reduceDIte]
          have hmod_red : (u.1 % 9 ^ L) % 9 ^ L = u.1 % 9 ^ L :=
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
          rw [hmod_red]
          by_cases hm0 : u.1 % 9 ^ L = 0
          · exfalso
            let br : Fin (3 ^ L) := ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
            apply hbr br; apply Fin.ext
            rw [localBranchRootIdx_val]
            have hdiv := Nat.div_add_mod u.1 (9 ^ L)
            dsimp [br]; rw [hm0, Nat.add_zero] at hdiv; linarith
          · simp only [hm0, ↓reduceIte]
        · simp only [hu_d, ↓reduceDIte]
    rw [Finset.sum_eq_single β₀]
    · simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hx_eq, ↓reduceIte, mul_one]
      unfold prodQubitVec
      have hsub : (Finset.univ.image (localBranchRootIdx L)) ⊆
          (Finset.univ : Finset (Fin (ftConcatM L))) := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun b₁ _ b₂ _ h => injective_localBranchRootIdx L h)]
        refine Finset.prod_congr rfl fun br _ => ?_
        rw [mkRootProdVec_root, cssLogicalPhase_concatShorCode_zero]
        rfl
      · intro u _ hnot
        have hne : ∀ br : Fin (3 ^ L), u ≠ localBranchRootIdx L br := by
          intro br heq; apply hnot
          exact Finset.mem_image.2 ⟨br, Finset.mem_univ _, heq.symm⟩
        rw [hout u hne, mkRootProdVec_ne_root L _ (fun _ => qubitKet 0) w hne,
          mkRootProdVec_qubitKet_apply L (fun _ => 0) w u]
        simp [qubitKet]
    · intro β _ hne
      have hx_ne : x ≠ mkStrideDataWitBits (Nat.zero_add L) (e1 β) w := by
        intro heq; apply hne; funext br
        have h1 := congrFun heq (localBranchRootIdx L br)
        have hpos : 0 < 9 ^ L := by positivity
        have hval := localBranchRootIdx_val L br
        have hlt : (localBranchRootIdx L br).1 < 3 ^ L * 9 ^ L := by
          rw [hval]; exact Nat.mul_lt_mul_of_pos_right br.2 hpos
        have hm : ((localBranchRootIdx L br).1 % 9 ^ L) % 9 ^ L = 0 := by
          rw [hval, Nat.mul_mod_left, Nat.zero_mod]
        have hd : (localBranchRootIdx L br).1 / 9 ^ L = br.1 := by
          rw [hval]; exact Nat.mul_div_left br.1 hpos
        dsimp [β₀]; rw [h1]; unfold mkStrideDataWitBits
        simp only [hlt, ↓reduceDIte, hm, ↓reduceIte]
        dsimp [e1]; congr 1; exact Fin.ext hd.symm
      simp [Pi.smul_apply, abnBasisKet, hx_ne]
    · intro h; exact absurd (Finset.mem_univ β₀) h
  · push Not at hout
    rcases hout with ⟨u₀, hu₀_not, hu₀_ne⟩
    have hlhs : prodQubitVec (mkRootProdVec L (fun _ => pmQubit z) w) x = 0 := by
      unfold prodQubitVec
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      rw [mkRootProdVec_ne_root L _ (fun _ => qubitKet 0) w hu₀_not,
        mkRootProdVec_qubitKet_apply L (fun _ => 0) w u₀]
      unfold qubitKet
      exact ite_eq_right_iff.2 fun heq => absurd heq hu₀_ne
    rw [hlhs]; symm
    refine Finset.sum_eq_zero fun β _ => ?_
    have hx_ne : x ≠ mkStrideDataWitBits (Nat.zero_add L) (e1 β) w := by
      intro heq; apply hu₀_ne; rw [heq]
      unfold mkStrideDataWitBits
      by_cases hd : u₀.1 < 3 ^ L * 9 ^ L
      · simp only [hd, ↓reduceDIte]
        have hmod_red : (u₀.1 % 9 ^ L) % 9 ^ L = u₀.1 % 9 ^ L :=
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
        rw [hmod_red]
        by_cases hm0 : u₀.1 % 9 ^ L = 0
        · exfalso
          let br : Fin (3 ^ L) := ⟨u₀.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
          apply hu₀_not br; apply Fin.ext
          rw [localBranchRootIdx_val]
          have hdiv := Nat.div_add_mod u₀.1 (9 ^ L)
          dsimp [br]; rw [hm0, Nat.add_zero] at hdiv; linarith
        · simp only [hm0, ↓reduceIte]
      · simp only [hd, ↓reduceDIte]
    simp [Pi.smul_apply, abnBasisKet, hx_ne]

theorem abnLayerUnitary_branchRootHadamardLayer_mulVec (L : ℕ)
    (G : Fin (3 ^ L) → (Fin 2 → ℂ)) (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (branchRootHadamardLayer L) *ᵥ prodQubitVec (mkRootProdVec L G w) =
      prodQubitVec (mkRootProdVec L (fun br => hadamard1Q *ᵥ G br) w) := by
  unfold branchRootHadamardLayer
  rw [abnLayerUnitary_padDisjointGates, abnLayerUnitary_mkHadamardGateList_mulVec_prodQubitVec]
  congr 1; funext u
  have hnd_fst := nodup_map_fst_of_nodup_flat (branchRootHadamardPairs_nodup_flat L)
  by_cases hbr : ∃ br : Fin (3 ^ L), u = localBranchRootIdx L br
  · rcases hbr with ⟨br, rfl⟩
    have hmem : (localBranchRootIdx L br, localBranchDummyRootIdx L br) ∈
        branchRootHadamardPairs L := by
      unfold branchRootHadamardPairs
      exact List.mem_map.2 ⟨br, List.mem_finRange br, rfl⟩
    have hup := applyHadamardUpdates_fst_of_nodup (branchRootHadamardPairs L)
      (mkRootProdVec L G w) hnd_fst _ hmem
    dsimp only at hup
    rw [hup, mkRootProdVec_root, mkRootProdVec_root]
  · push Not at hbr
    rw [applyHadamardUpdates_of_not_fst, mkRootProdVec_ne_root L G _ w hbr]
    intro p hp
    unfold branchRootHadamardPairs at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨br, _, rfl⟩
    exact hbr br

theorem abnLayerUnitary_branchRootHadamardLayer_prep (L : ℕ)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (branchRootHadamardLayer L) *ᵥ
        abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w) =
      localStridePhaseState (Nat.zero_add L) 0 w := by
  rw [← prodQubitVec_mkRootProdVec_qubitKet L (fun _ => 0) w,
    abnLayerUnitary_branchRootHadamardLayer_mulVec]
  simp_rw [hadamard1Q_mulVec_qubitKet]
  exact prodQubitVec_mkRootProdVec_pmQubit L 0 w

theorem abnLayerUnitary_branchRootHadamardLayer_dec (L : ℕ) (z : Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (branchRootHadamardLayer L) *ᵥ
        localStridePhaseState (Nat.zero_add L) z w =
      abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w) := by
  rw [← prodQubitVec_mkRootProdVec_pmQubit L z w,
    abnLayerUnitary_branchRootHadamardLayer_mulVec]
  simp_rw [hadamard1Q_mulVec_pmQubit]
  exact prodQubitVec_mkRootProdVec_qubitKet L (fun _ => z) w

private theorem shorEncLevelLayer_congr {L lv₁ r₁ lv₂ r₂ : ℕ}
    (h₁ : lv₁ + 1 + r₁ = L) (h₂ : lv₂ + 1 + r₂ = L) (hlv : lv₁ = lv₂)
    (s₁ s₂ : Fin 6) (hs : s₁ = s₂) :
    shorEncLevelLayer h₁ s₁ = shorEncLevelLayer h₂ s₂ := by
  subst hlv; subst hs
  have hr : r₁ = r₂ := by omega
  subst hr; rfl

private theorem shorDecLevelLayer_congr {L lv₁ r₁ lv₂ r₂ : ℕ}
    (h₁ : lv₁ + 1 + r₁ = L) (h₂ : lv₂ + 1 + r₂ = L) (hlv : lv₁ = lv₂)
    (s₁ s₂ : Fin 16) (hs : s₁ = s₂) :
    shorDecLevelLayer h₁ s₁ = shorDecLevelLayer h₂ s₂ := by
  subst hlv; subst hs
  have hr : r₁ = r₂ := by omega
  subst hr; rfl

private theorem localStridePhaseState_congr {L lv₁ r₁ lv₂ r₂ : ℕ}
    (h₁ : lv₁ + r₁ = L) (h₂ : lv₂ + r₂ = L) (hlv : lv₁ = lv₂)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    localStridePhaseState h₁ z w = localStridePhaseState h₂ z w := by
  subst hlv
  have hr : r₁ = r₂ := by omega
  subst hr; rfl

/-- Single-block layer schedule lifted to `Fin D`. -/
def localConcatLayersFin (inst : Bool) (D L : ℕ) (ℓ : Fin D) :
    List (ABNTwoQubitGate (ftConcatM L)) :=
  localConcatLayerNat inst L ℓ.1

theorem localConcatLayerNat_enc {L k : ℕ} (inst : Bool) (hk : k < L) (s : Fin 6) :
    have hlv : k + 1 + (L - 1 - k) = L := by omega
    localConcatLayerNat inst L (1 + 6 * k + s.1) = shorEncLevelLayer hlv s := by
  intro hlv
  have hs := s.2
  have hnot0 : ¬ (1 + 6 * k + s.1 = 0) := by omega
  have hle : 1 + 6 * k + s.1 ≤ 6 * L := by omega
  have hdiv : (1 + 6 * k + s.1 - 1) / 6 = k := by omega
  have hmod : (1 + 6 * k + s.1 - 1) % 6 = s.1 := by omega
  unfold localConcatLayerNat
  simp only [hnot0, hle, ↓reduceDIte]
  exact shorEncLevelLayer_congr _ hlv hdiv _ s (Fin.ext hmod)

theorem localConcatLayerNat_dec {L k : ℕ} (inst : Bool) (hk : k < L) (s : Fin 16) :
    have hlv : (L - 1 - k) + 1 + k = L := by omega
    localConcatLayerNat inst L ((6 * L + 4) + 16 * k + s.1) = shorDecLevelLayer hlv s := by
  intro hlv
  have hs := s.2
  have h1 : ¬ ((6 * L + 4) + 16 * k + s.1 = 0) := by omega
  have h2 : ¬ ((6 * L + 4) + 16 * k + s.1 ≤ 6 * L) := by omega
  have h3 : ¬ ((6 * L + 4) + 16 * k + s.1 = 6 * L + 1) := by omega
  have h4 : ¬ ((6 * L + 4) + 16 * k + s.1 = 6 * L + 2) := by omega
  have h5 : ¬ ((6 * L + 4) + 16 * k + s.1 = 6 * L + 3) := by omega
  have h6 : (6 * L + 4) + 16 * k + s.1 < 22 * L + 4 := by omega
  have hmod : (((6 * L + 4) + 16 * k + s.1) - (6 * L + 4)) % 16 = s.1 := by omega
  unfold localConcatLayerNat
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
  exact shorDecLevelLayer_congr _ hlv (by omega) _ s (Fin.ext hmod)

theorem localConcat_enc_levels {D L : ℕ} (inst : Bool) (hMem : 6 * L + 1 ≤ D)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    ∀ (k : ℕ) (hk : k ≤ L),
      abnCircuitRangeApply (localConcatLayersFin inst D L) 1 (6 * k)
          (localStridePhaseState (Nat.zero_add L) z w) =
        localStridePhaseState (show k + (L - k) = L by omega) z w
  | 0, _ => rfl
  | k + 1, hk1 => by
      have hk_lt : k < L := Nat.lt_of_succ_le hk1
      have h6 : 6 * (k + 1) = 6 * k + (1 + (1 + (1 + (1 + (1 + 1))))) := by omega
      rw [h6, abnCircuitRangeApply_add, localConcat_enc_levels inst hMem z w k hk_lt.le]
      repeat rw [abnCircuitRangeApply_add]
      have hlt0 : 1 + 6 * k < D := by omega
      have hlt1 : 1 + 6 * k + 1 < D := by omega
      have hlt2 : 1 + 6 * k + 1 + 1 < D := by omega
      have hlt3 : 1 + 6 * k + 1 + 1 + 1 < D := by omega
      have hlt4 : 1 + 6 * k + 1 + 1 + 1 + 1 < D := by omega
      have hlt5 : 1 + 6 * k + 1 + 1 + 1 + 1 + 1 < D := by omega
      rw [abnCircuitRangeApply_one _ hlt0,
          abnCircuitRangeApply_one _ hlt1,
          abnCircuitRangeApply_one _ hlt2,
          abnCircuitRangeApply_one _ hlt3,
          abnCircuitRangeApply_one _ hlt4,
          abnCircuitRangeApply_one _ hlt5]
      have hl0 : localConcatLayersFin inst D L ⟨1 + 6 * k, hlt0⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (0 : Fin 6).1) := rfl
      have hl1 : localConcatLayersFin inst D L ⟨1 + 6 * k + 1, hlt1⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (1 : Fin 6).1) := rfl
      have hl2 : localConcatLayersFin inst D L ⟨1 + 6 * k + 1 + 1, hlt2⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (2 : Fin 6).1) := rfl
      have hl3 : localConcatLayersFin inst D L ⟨1 + 6 * k + 1 + 1 + 1, hlt3⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (3 : Fin 6).1) := rfl
      have hl4 : localConcatLayersFin inst D L ⟨1 + 6 * k + 1 + 1 + 1 + 1, hlt4⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (4 : Fin 6).1) := rfl
      have hl5 : localConcatLayersFin inst D L ⟨1 + 6 * k + 1 + 1 + 1 + 1 + 1, hlt5⟩ =
          localConcatLayerNat inst L (1 + 6 * k + (5 : Fin 6).1) := rfl
      have hprev : k + ((L - 1 - k) + 1) = L := by omega
      have hlv : k + 1 + (L - 1 - k) = L := by omega
      have hst_in : localStridePhaseState (show k + (L - k) = L by omega) z w =
          localStridePhaseState hprev z w :=
        localStridePhaseState_congr (show k + (L - k) = L by omega) hprev rfl z w
      have hst_out : localStridePhaseState hlv z w =
          localStridePhaseState (show k + 1 + (L - (k + 1)) = L by omega) z w :=
        localStridePhaseState_congr hlv (show k + 1 + (L - (k + 1)) = L by omega) rfl z w
      rw [hl0, hl1, hl2, hl3, hl4, hl5,
        localConcatLayerNat_enc inst hk_lt 0,
        localConcatLayerNat_enc inst hk_lt 1,
        localConcatLayerNat_enc inst hk_lt 2,
        localConcatLayerNat_enc inst hk_lt 3,
        localConcatLayerNat_enc inst hk_lt 4,
        localConcatLayerNat_enc inst hk_lt 5,
        hst_in,
        shorEncLevel_mulVec_localStridePhaseState hprev hlv z w,
        hst_out]

theorem localConcat_dec_levels {D L : ℕ} (inst : Bool) (hDec : 22 * L + 4 ≤ D)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    ∀ (k : ℕ) (hk : k ≤ L),
      abnCircuitRangeApply (localConcatLayersFin inst D L) (6 * L + 4) (16 * k)
          (localStridePhaseState (Nat.add_zero L) z w) =
        localStridePhaseState (show (L - k) + k = L by omega) z w
  | 0, _ => rfl
  | k + 1, hk1 => by
      have hk_lt : k < L := Nat.lt_of_succ_le hk1
      have h16 : 16 * (k + 1) = 16 * k + 16 := by omega
      rw [h16, abnCircuitRangeApply_add, localConcat_dec_levels inst hDec z w k hk_lt.le]
      let base := (6 * L + 4) + 16 * k
      have hlv : (L - 1 - k) + 1 + k = L := by omega
      have hprev : (L - 1 - k) + (k + 1) = L := by omega
      have expand_step : ∀ (m : ℕ) (hm : m < 16) (ξ : ABNOut (ftConcatM L) → ℂ),
          abnCircuitRangeApply (localConcatLayersFin inst D L) base (m + 1) ξ =
            abnLayerUnitary (shorDecLevelLayer hlv ⟨m, hm⟩) *ᵥ
              abnCircuitRangeApply (localConcatLayersFin inst D L) base m ξ := by
        intro m hm ξ
        rw [abnCircuitRangeApply.eq_2]
        have hlt : base + m < D := by dsimp [base]; omega
        simp only [hlt, ↓reduceDIte]
        have hlay : localConcatLayersFin inst D L ⟨base + m, hlt⟩ =
            shorDecLevelLayer hlv ⟨m, hm⟩ := by
          dsimp [localConcatLayersFin, base]
          exact localConcatLayerNat_dec inst hk_lt ⟨m, hm⟩
        rw [hlay]
      change abnCircuitRangeApply (localConcatLayersFin inst D L) base 16 _ = _
      rw [expand_step 15 (by decide), expand_step 14 (by decide), expand_step 13 (by decide),
          expand_step 12 (by decide), expand_step 11 (by decide), expand_step 10 (by decide),
          expand_step 9 (by decide), expand_step 8 (by decide), expand_step 7 (by decide),
          expand_step 6 (by decide), expand_step 5 (by decide), expand_step 4 (by decide),
          expand_step 3 (by decide), expand_step 2 (by decide), expand_step 1 (by decide),
          expand_step 0 (by decide)]
      dsimp only [abnCircuitRangeApply]
      have hfin : ∀ (m : ℕ) (hm : m < 16) (s : Fin 16), s.1 = m →
          (⟨m, hm⟩ : Fin 16) = s := fun _ _ _ hs => Fin.ext hs.symm
      have hst_in : localStridePhaseState (show (L - k) + k = L by omega) z w =
          localStridePhaseState hlv z w :=
        localStridePhaseState_congr (show (L - k) + k = L by omega) hlv (by omega) z w
      have hst_out : localStridePhaseState hprev z w =
          localStridePhaseState (show (L - (k + 1)) + (k + 1) = L by omega) z w :=
        localStridePhaseState_congr hprev (show (L - (k + 1)) + (k + 1) = L by omega) (by omega) z w
      rw [hfin 15 _ 15 rfl, hfin 14 _ 14 rfl, hfin 13 _ 13 rfl, hfin 12 _ 12 rfl,
          hfin 11 _ 11 rfl, hfin 10 _ 10 rfl, hfin 9 _ 9 rfl, hfin 8 _ 8 rfl,
          hfin 7 _ 7 rfl, hfin 6 _ 6 rfl, hfin 5 _ 5 rfl, hfin 4 _ 4 rfl,
          hfin 3 _ 3 rfl, hfin 2 _ 2 rfl, hfin 1 _ 1 rfl, hfin 0 _ 0 rfl,
          hst_in,
          shorDecLevel_mulVec_localStridePhaseState hprev hlv z w,
          hst_out]

/-- Bit-level effect of `concatRepCopyLayer L`: XORs `localBranchRootIdx L br` onto
`localConcatRepIdx L br` and leaves all other intra-block wires unchanged. -/
def applyConcatRepCopyBits (L : ℕ) (x : ABNOut (ftConcatM L)) : ABNOut (ftConcatM L) :=
  fun u =>
    if hu : 2 * 64 ^ L ≤ u.1 ∧ u.1 < 2 * 64 ^ L + 3 ^ L then
      let br : Fin (3 ^ L) := ⟨u.1 - 2 * 64 ^ L, by omega⟩
      x (localBranchRootIdx L br) + x u
    else x u

theorem applyConcatRepCopyBits_rep (L : ℕ) (x : ABNOut (ftConcatM L)) (br : Fin (3 ^ L)) :
    applyConcatRepCopyBits L x (localConcatRepIdx L br) =
      x (localBranchRootIdx L br) + x (localConcatRepIdx L br) := by
  unfold applyConcatRepCopyBits
  have h1 : 2 * 64 ^ L ≤ (localConcatRepIdx L br).1 := by dsimp [localConcatRepIdx]; omega
  have h2 : (localConcatRepIdx L br).1 < 2 * 64 ^ L + 3 ^ L := by
    dsimp [localConcatRepIdx]; have := br.2; omega
  have hbr : (⟨(localConcatRepIdx L br).1 - 2 * 64 ^ L, by omega⟩ : Fin (3 ^ L)) = br := by
    ext; dsimp [localConcatRepIdx]; omega
  simp [h1, h2, hbr]

theorem applyConcatRepCopyBits_ne_rep (L : ℕ) (x : ABNOut (ftConcatM L)) {u : Fin (ftConcatM L)}
    (hne : ∀ br : Fin (3 ^ L), u ≠ localConcatRepIdx L br) :
    applyConcatRepCopyBits L x u = x u := by
  unfold applyConcatRepCopyBits
  split_ifs with hu
  · exfalso
    let br : Fin (3 ^ L) := ⟨u.1 - 2 * 64 ^ L, by omega⟩
    apply hne br; ext; dsimp [localConcatRepIdx, br]; omega
  · rfl

theorem abnLayerUnitary_concatRepCopyLayer_mulVec (L : ℕ) (x : ABNOut (ftConcatM L)) :
    abnLayerUnitary (concatRepCopyLayer L) *ᵥ abnBasisKet x =
      abnBasisKet (applyConcatRepCopyBits L x) := by
  unfold concatRepCopyLayer
  rw [abnLayerUnitary_padDisjointGates, ← prodQubitVec_qubitKet x,
    ← prodQubitVec_qubitKet (applyConcatRepCopyBits L x),
    abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat x
      (concatRepCopyPairs L) (concatRepCopyPairs_ne L) (concatRepCopyPairs_nodup_flat L)
      (fun v => qubitKet (x v)) (fun _ _ => rfl)]
  congr 1; funext u
  have hnd_snd := nodup_map_snd_of_nodup_flat (concatRepCopyPairs_nodup_flat L)
  by_cases hrep : ∃ br : Fin (3 ^ L), u = localConcatRepIdx L br
  · rcases hrep with ⟨br, rfl⟩
    have hm : (localBranchRootIdx L br, localConcatRepIdx L br) ∈ concatRepCopyPairs L := by
      unfold concatRepCopyPairs
      exact List.mem_map.2 ⟨br, List.mem_finRange br, rfl⟩
    have hup := applyCtrlUpdates_targ_of_nodup pauliXMat x (concatRepCopyPairs L)
      (fun v => qubitKet (x v)) hnd_snd _ hm
    dsimp only at hup
    rw [hup, applyConcatRepCopyBits_rep]
    funext b
    rcases fin2_eq_zero_or_one (x (localBranchRootIdx L br)) with hc0 | hc1 <;>
      rcases fin2_eq_zero_or_one (x (localConcatRepIdx L br)) with ht0 | ht1
    · rw [hc0, ht0]; fin_cases b <;> simp [condMat, Matrix.one_apply, Matrix.mulVec, dotProduct, qubitKet]
    · rw [hc0, ht1]; fin_cases b <;> simp [condMat, Matrix.one_apply, Matrix.mulVec, dotProduct, qubitKet]
    · rw [hc1, ht0]; fin_cases b <;> simp [condMat, pauliXMat, SinglePauli.mat, Matrix.mulVec, dotProduct, qubitKet]
    · rw [hc1, ht1]; fin_cases b <;> simp [condMat, pauliXMat, SinglePauli.mat, Matrix.mulVec, dotProduct, qubitKet]
  · push Not at hrep
    rw [applyConcatRepCopyBits_ne_rep L x hrep, applyCtrlUpdates_of_not_targ]
    intro p hp
    unfold concatRepCopyPairs at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨br, _, rfl⟩
    exact hrep br

/-! ## 3. Single-Block Prefix (`0 .. 6L + 1`), Suffix (`6L + 4 .. D`), and Global `2^D` Lifting -/

theorem localConcat_prefix_basis {D L : ℕ} (inst : Bool) (hMem : 6 * L + 1 < D)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnCircuitRangeApply (localConcatLayersFin inst D L) 0 (6 * L + 1)
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) =
      localStridePhaseState (Nat.add_zero L) 0 w := by
  have hsplit : 6 * L + 1 = 1 + 6 * L := by omega
  rw [hsplit, abnCircuitRangeApply_add]
  have h0lt : 0 < D := by omega
  rw [abnCircuitRangeApply_one _ h0lt]
  have hlay0 : localConcatLayersFin inst D L ⟨0, h0lt⟩ = branchRootHadamardLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat; simp
  rw [hlay0, abnLayerUnitary_branchRootHadamardLayer_prep,
    localConcat_enc_levels (D := D) inst hMem.le 0 w L (le_refl L)]
  exact localStridePhaseState_congr _ (Nat.add_zero L) rfl 0 w

theorem mkStrideDataWitBits_zero_root (L : ℕ) (z : Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) (br : Fin (3 ^ L)) :
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w (localBranchRootIdx L br) = z := by
  have hpos : 0 < 9 ^ L := by positivity
  have hval := localBranchRootIdx_val L br
  have hlt : (localBranchRootIdx L br).1 < 3 ^ L * 9 ^ L := by
    rw [hval]; exact Nat.mul_lt_mul_of_pos_right br.2 hpos
  have hm : ((localBranchRootIdx L br).1 % 9 ^ L) % 9 ^ L = 0 := by
    rw [hval, Nat.mul_mod_left, Nat.zero_mod]
  unfold mkStrideDataWitBits
  simp [hlt, hm]

theorem mkStrideDataWitBits_zero_rep (L : ℕ) (z : Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) (br : Fin (3 ^ L)) :
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w (localConcatRepIdx L br) = 0 := by
  have hnot_d : ¬ ((localConcatRepIdx L br).1 < 3 ^ L * 9 ^ L) := by
    dsimp [localConcatRepIdx]
    have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
    unfold ftConcatCodeLen at h1; omega
  have hnot_w : ¬ (ftConcatAncPerBlock L ≤ (localConcatRepIdx L br).1) :=
    Nat.not_le.2 (localConcatRepIdx_lt_anc L br)
  unfold mkStrideDataWitBits
  simp [hnot_d, hnot_w]

theorem mkStrideDataWitBits_wit {L lv r : ℕ} (h : lv + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) (idx : Fin (ftConcatCodeLen L)) :
    mkStrideDataWitBits h α w (localConcatWitIdx L idx) = w idx := by
  have hge := anc_le_localConcatWitIdx L idx
  have hnot_d : ¬ ((localConcatWitIdx L idx).1 < 3 ^ L * 9 ^ L) := by
    have hlt : 3 ^ L * 9 ^ L < ftConcatAncPerBlock L := by
      have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
      have h2 := four_sixtyFour_le_ftConcatAncPerBlock L
      have hpos : 0 < 64 ^ L := by positivity
      unfold ftConcatCodeLen at h1; omega
    omega
  unfold mkStrideDataWitBits
  simp only [hnot_d, ↓reduceDIte, hge]
  congr 1; ext; dsimp [localConcatWitIdx]; omega

theorem localConcat_suffix_basis {D L : ℕ} (inst : Bool) (hSched : 29 * L + 6 < D)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    ∃ y : ABNOut (ftConcatM L),
      abnCircuitRangeApply (localConcatLayersFin inst D L) (6 * L + 4) (D - (6 * L + 4))
          (localStridePhaseState (Nat.add_zero L) z w) =
        abnBasisKet y ∧
      y (localConcatAccIdx L) = z ∧
      (∀ br : Fin (3 ^ L), y (localConcatRepIdx L br) = z) ∧
      (∀ idx : Fin (ftConcatCodeLen L), y (localConcatWitIdx L idx) = w idx) := by
  have hsplit : D - (6 * L + 4) =
      16 * L + (1 + (1 + (7 * L + (D - (29 * L + 6))))) := by omega
  rw [hsplit, abnCircuitRangeApply_add]
  have hdec := localConcat_dec_levels (D := D) inst (by omega) z w L (le_refl L)
  have hst0 : localStridePhaseState (show (L - L) + L = L by omega) z w =
      localStridePhaseState (Nat.zero_add L) z w :=
    localStridePhaseState_congr _ (Nat.zero_add L) (Nat.sub_self L) z w
  rw [hdec, hst0]
  have hbase1 : (6 * L + 4) + 16 * L = 22 * L + 4 := by omega
  rw [hbase1, abnCircuitRangeApply_add]
  have hlt_bh : 22 * L + 4 < D := by omega
  rw [abnCircuitRangeApply_one _ hlt_bh]
  have hlay_bh : localConcatLayersFin inst D L ⟨22 * L + 4, hlt_bh⟩ =
      branchRootHadamardLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have h1 : ¬ (22 * L + 4 = 0) := by omega
    have h2 : ¬ (22 * L + 4 ≤ 6 * L) := by omega
    have h3 : ¬ (22 * L + 4 = 6 * L + 1) := by omega
    have h4 : ¬ (22 * L + 4 = 6 * L + 2) := by omega
    have h5 : ¬ (22 * L + 4 = 6 * L + 3) := by omega
    have h6 : ¬ (22 * L + 4 < 22 * L + 4) := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte, ↓reduceIte]
  rw [hlay_bh, abnLayerUnitary_branchRootHadamardLayer_dec]
  have hbase2 : (22 * L + 4) + 1 = 22 * L + 5 := by omega
  rw [hbase2, abnCircuitRangeApply_add]
  have hlt_rc : 22 * L + 5 < D := by omega
  rw [abnCircuitRangeApply_one _ hlt_rc]
  have hlay_rc : localConcatLayersFin inst D L ⟨22 * L + 5, hlt_rc⟩ =
      concatRepCopyLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have h1 : ¬ (22 * L + 5 = 0) := by omega
    have h2 : ¬ (22 * L + 5 ≤ 6 * L) := by omega
    have h3 : ¬ (22 * L + 5 = 6 * L + 1) := by omega
    have h4 : ¬ (22 * L + 5 = 6 * L + 2) := by omega
    have h5 : ¬ (22 * L + 5 = 6 * L + 3) := by omega
    have h6 : ¬ (22 * L + 5 < 22 * L + 4) := by omega
    have h7 : ¬ (22 * L + 5 = 22 * L + 4) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, ↓reduceIte]
  rw [hlay_rc, abnLayerUnitary_concatRepCopyLayer_mulVec]
  have hbase3 : (22 * L + 5) + 1 = 22 * L + 6 := by omega
  rw [hbase3, abnCircuitRangeApply_add]
  let x_rc := applyConcatRepCopyBits L (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w)
  have hmaj_sched : ∀ r : ℕ, r < 7 * L →
      ∃ hr : (22 * L + 6) + r < D,
        localConcatLayersFin inst D L ⟨(22 * L + 6) + r, hr⟩ =
          maj3TreeLayer (ftConcatM L) L (localBranchRootIdx L)
            (injective_localBranchRootIdx L) r := by
    intro r hr
    refine ⟨by omega, ?_⟩
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have h1 : ¬ ((22 * L + 6) + r = 0) := by omega
    have h2 : ¬ ((22 * L + 6) + r ≤ 6 * L) := by omega
    have h3 : ¬ ((22 * L + 6) + r = 6 * L + 1) := by omega
    have h4 : ¬ ((22 * L + 6) + r = 6 * L + 2) := by omega
    have h5 : ¬ ((22 * L + 6) + r = 6 * L + 3) := by omega
    have h6 : ¬ ((22 * L + 6) + r < 22 * L + 4) := by omega
    have h7 : ¬ ((22 * L + 6) + r = 22 * L + 4) := by omega
    have h8 : ¬ ((22 * L + 6) + r = 22 * L + 5) := by omega
    have h9 : (22 * L + 6) + r < 29 * L + 6 := by omega
    have hsub : (22 * L + 6) + r - (22 * L + 6) = r := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hsub, ↓reduceDIte, ↓reduceIte]
  rcases abnCircuitRangeApply_maj3Tree (layers := localConcatLayersFin inst D L) (t₀ := 22 * L + 6)
    (injective_localBranchRootIdx L) hmaj_sched x_rc with
    ⟨y, hy_eq, hy_out, hy_root⟩
  rw [hy_eq]
  have hbase4 : (22 * L + 6) + 7 * L = 29 * L + 6 := by omega
  rw [hbase4, abnCircuitRangeApply_eq_self_of_all_U_eq_one _ (29 * L + 6) (D - (29 * L + 6))]
  · refine ⟨y, rfl, ?_, ?_, ?_⟩
    · unfold localConcatAccIdx
      rw [hy_root]
      have hconst : (fun a : Fin (3 ^ L) => x_rc (localBranchRootIdx L a)) = fun _ => z := by
        funext a
        dsimp [x_rc]
        have hne_rep : ∀ br : Fin (3 ^ L),
            localBranchRootIdx L a ≠ localConcatRepIdx L br :=
          fun br => localConcatDataIdx_ne_rep L _ br
        rw [applyConcatRepCopyBits_ne_rep L _ hne_rep]
        exact mkStrideDataWitBits_zero_root L z w a
      rw [hconst]
      exact maj3Tree_const L z
    · intro br
      rw [hy_out (localConcatRepIdx L br)
        (fun a => (localConcatDataIdx_ne_rep L _ br).symm)]
      dsimp [x_rc]
      rw [applyConcatRepCopyBits_rep]
      have hr1 := mkStrideDataWitBits_zero_root L z w br
      have hr2 := mkStrideDataWitBits_zero_rep L z w br
      change mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w (localBranchRootIdx L br) +
        mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => z) w (localConcatRepIdx L br) = z
      rw [hr1, hr2, add_zero]
    · intro idx
      rw [hy_out (localConcatWitIdx L idx)
        (fun a => (localConcatDataIdx_ne_wit L _ idx).symm)]
      dsimp [x_rc]
      have hw_ne_rep : ∀ br : Fin (3 ^ L),
          localConcatWitIdx L idx ≠ localConcatRepIdx L br := by
        intro br h
        have hlt := localConcatRepIdx_lt_anc L br
        have hge := anc_le_localConcatWitIdx L idx
        rw [← h] at hlt; omega
      rw [applyConcatRepCopyBits_ne_rep L _ hw_ne_rep, mkStrideDataWitBits_wit]
  · intro r hr g hg
    dsimp [localConcatLayersFin] at hg
    unfold localConcatLayerNat at hg
    have h1 : ¬ ((29 * L + 6) + r = 0) := by omega
    have h2 : ¬ ((29 * L + 6) + r ≤ 6 * L) := by omega
    have h3 : ¬ ((29 * L + 6) + r = 6 * L + 1) := by omega
    have h4 : ¬ ((29 * L + 6) + r = 6 * L + 2) := by omega
    have h5 : ¬ ((29 * L + 6) + r = 6 * L + 3) := by omega
    have h6 : ¬ ((29 * L + 6) + r < 22 * L + 4) := by omega
    have h7 : ¬ ((29 * L + 6) + r = 22 * L + 4) := by omega
    have h8 : ¬ ((29 * L + 6) + r = 22 * L + 5) := by omega
    have h9 : ¬ ((29 * L + 6) + r < 29 * L + 6) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, ↓reduceDIte] at hg
    exact padDisjointGates_nil_U_eq_one _ g hg

/-! ## 4. Global `tileConcatBlocks` Tensor-Product Lifting and Clause-1 Prefix / Suffix Theorems -/

/-- Block slice `u ↦ x (ftConcatBlockWire hqD b u)` of a global `2^D`-qubit string `x`. -/
def ftConcatSlice {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x : ABNOut (2 ^ D)) (b : Fin (ftConcatR D L)) : ABNOut (ftConcatM L) :=
  fun u => x (ftConcatBlockWire hqD b u)

/-- Equivalence `ABNOut (2^D) ≃ (Fin R → ABNOut M)` induced by `ftConcatBlockEquiv hqD`. -/
def ftConcatOutEquiv {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ABNOut (2 ^ D) ≃ (Fin (ftConcatR D L) → ABNOut (ftConcatM L)) where
  toFun x b u := x (ftConcatBlockWire hqD b u)
  invFun fx w := fx ((ftConcatBlockEquiv hqD).symm w).1 ((ftConcatBlockEquiv hqD).symm w).2
  left_inv x := by
    funext w
    change x (ftConcatBlockEquiv hqD ((ftConcatBlockEquiv hqD).symm w)) = x w
    rw [(ftConcatBlockEquiv hqD).apply_symm_apply]
  right_inv fx := by
    funext b u
    change fx ((ftConcatBlockEquiv hqD).symm (ftConcatBlockEquiv hqD (b, u))).1
      ((ftConcatBlockEquiv hqD).symm (ftConcatBlockEquiv hqD (b, u))).2 = fx b u
    rw [(ftConcatBlockEquiv hqD).symm_apply_apply]

theorem abnBasisKet_eq_prod_ftConcatSlice {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (y : ABNOut (2 ^ D)) :
    abnBasisKet y = fun x => ∏ b : Fin (ftConcatR D L),
      abnBasisKet (ftConcatSlice hqD y b) (ftConcatSlice hqD x b) := by
  funext x
  unfold abnBasisKet
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ b₀ : Fin (ftConcatR D L),
        ftConcatSlice hqD x b₀ ≠ ftConcatSlice hqD y b₀ := by
      by_contra hall; push Not at hall
      exact hxy ((ftConcatOutEquiv hqD).injective (funext hall))
    rcases hex with ⟨b₀, hb₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])

theorem abnGateUnitary_liftConcatBlockGate_mulVec_prod {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D)
    (b₀ : Fin (ftConcatR D L)) (g₀ : ABNTwoQubitGate (ftConcatM L))
    (φ : Fin (ftConcatR D L) → (ABNOut (ftConcatM L) → ℂ)) :
    abnGateUnitary (liftConcatBlockGate hqD b₀ g₀) *ᵥ
        (fun y => ∏ b, φ b (ftConcatSlice hqD y b)) =
      fun x => ∏ b : Fin (ftConcatR D L),
        (Function.update φ b₀ (abnGateUnitary g₀ *ᵥ φ b₀) b) (ftConcatSlice hqD x b) := by
  have hentry : ∀ x y : ABNOut (2 ^ D),
      abnGateUnitary (liftConcatBlockGate hqD b₀ g₀) x y =
        ∏ b : Fin (ftConcatR D L),
          if b = b₀ then abnGateUnitary g₀ (ftConcatSlice hqD x b) (ftConcatSlice hqD y b)
          else if ftConcatSlice hqD x b = ftConcatSlice hqD y b then 1 else 0 := by
    intro x y
    have hiff :
        (∀ w : Fin (2 ^ D),
          w ≠ (liftConcatBlockGate hqD b₀ g₀).j₁ →
          w ≠ (liftConcatBlockGate hqD b₀ g₀).j₂ → x w = y w) ↔
        ((∀ b : Fin (ftConcatR D L), b ≠ b₀ →
           ftConcatSlice hqD x b = ftConcatSlice hqD y b) ∧
         (∀ u : Fin (ftConcatM L), u ≠ g₀.j₁ → u ≠ g₀.j₂ →
           ftConcatSlice hqD x b₀ u = ftConcatSlice hqD y b₀ u)) := by
      constructor
      · intro hc
        refine ⟨fun b hb => ?_, fun u h1 h2 => ?_⟩
        · funext u
          dsimp [ftConcatSlice, liftConcatBlockGate] at *
          have hn1 : ftConcatBlockWire hqD b u ≠ ftConcatBlockWire hqD b₀ g₀.j₁ := fun h =>
            hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).1
          have hn2 : ftConcatBlockWire hqD b u ≠ ftConcatBlockWire hqD b₀ g₀.j₂ := fun h =>
            hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).1
          exact hc _ hn1 hn2
        · dsimp [ftConcatSlice, liftConcatBlockGate] at *
          have hn1 : ftConcatBlockWire hqD b₀ u ≠ ftConcatBlockWire hqD b₀ g₀.j₁ := fun h =>
            h1 (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).2
          have hn2 : ftConcatBlockWire hqD b₀ u ≠ ftConcatBlockWire hqD b₀ g₀.j₂ := fun h =>
            h2 (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h)).2
          exact hc _ hn1 hn2
      · rintro ⟨hother, h0⟩ w hn1 hn2
        let p := (ftConcatBlockEquiv hqD).symm w
        have hw : w = ftConcatBlockWire hqD p.1 p.2 :=
          ((ftConcatBlockEquiv hqD).apply_symm_apply w).symm
        by_cases hb : p.1 = b₀
        · rw [hw, hb]
          refine h0 p.2 (fun h => hn1 ?_) (fun h => hn2 ?_)
          · dsimp [liftConcatBlockGate]; rw [hw, hb, h]
          · dsimp [liftConcatBlockGate]; rw [hw, hb, h]
        · rw [hw]
          exact congrFun (hother p.1 hb) p.2
    unfold abnGateUnitary
    rw [Matrix.of_apply]
    split_ifs with hc
    · obtain ⟨hother, h0⟩ := hiff.mp hc
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
      have hrest : (∏ b ∈ Finset.univ.erase b₀,
          if b = b₀ then
            (Matrix.of fun u v : ABNOut (ftConcatM L) =>
              if ∀ w : Fin (ftConcatM L), w ≠ g₀.j₁ → w ≠ g₀.j₂ → u w = v w
              then g₀.U (u g₀.j₁, u g₀.j₂) (v g₀.j₁, v g₀.j₂) else 0)
              (ftConcatSlice hqD x b) (ftConcatSlice hqD y b)
          else if ftConcatSlice hqD x b = ftConcatSlice hqD y b then (1 : ℂ) else 0) = 1 := by
        refine Finset.prod_eq_one fun b hb => ?_
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        simp [hne, hother b hne]
      rw [hrest, mul_one]
      simp only [↓reduceIte, Matrix.of_apply]
      split_ifs
      rfl
    · by_cases hother : ∀ b : Fin (ftConcatR D L), b ≠ b₀ →
          ftConcatSlice hqD x b = ftConcatSlice hqD y b
      · have nh0 : ¬ (∀ u : Fin (ftConcatM L), u ≠ g₀.j₁ → u ≠ g₀.j₂ →
            ftConcatSlice hqD x b₀ u = ftConcatSlice hqD y b₀ u) :=
          fun h0 => hc (hiff.mpr ⟨hother, h0⟩)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
        simp only [↓reduceIte, Matrix.of_apply, nh0]
      · push Not at hother
        rcases hother with ⟨b₁, hb₁, hne₁⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ b₁) ?_
        simp [hb₁, hne₁]
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (ftConcatOutEquiv hqD).symm]
  have hpt : ∀ fy : Fin (ftConcatR D L) → ABNOut (ftConcatM L),
      abnGateUnitary (liftConcatBlockGate hqD b₀ g₀) x ((ftConcatOutEquiv hqD).symm fy) *
        (∏ b : Fin (ftConcatR D L),
          φ b (ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm fy) b)) =
      ∏ b : Fin (ftConcatR D L),
        ((if b = b₀ then abnGateUnitary g₀ (ftConcatSlice hqD x b) (fy b)
          else if ftConcatSlice hqD x b = fy b then 1 else 0) * φ b (fy b)) := by
    intro fy
    rw [hentry, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hy : ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm fy) b = fy b :=
      congrFun ((ftConcatOutEquiv hqD).apply_symm_apply fy) b
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun b yb =>
      (if b = b₀ then abnGateUnitary g₀ (ftConcatSlice hqD x b) yb
       else if ftConcatSlice hqD x b = yb then 1 else 0) * φ b yb)]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : b = b₀
  · subst hb
    rw [Function.update_self]
    simp only [Matrix.mulVec, dotProduct, ↓reduceIte]
  · rw [Function.update_of_ne hb, Finset.sum_eq_single (ftConcatSlice hqD x b)]
    · simp [hb]
    · intro yb _ hyb; simp [hb, Ne.symm hyb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem prod_liftConcatBlockGate_mulVec_prod {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b₀ : Fin (ftConcatR D L)) (G : List (ABNTwoQubitGate (ftConcatM L)))
    (φ : Fin (ftConcatR D L) → (ABNOut (ftConcatM L) → ℂ)) :
    (((G.map (liftConcatBlockGate hqD b₀)).map abnGateUnitary).prod) *ᵥ
        (fun y => ∏ b, φ b (ftConcatSlice hqD y b)) =
      fun x => ∏ b : Fin (ftConcatR D L),
        (Function.update φ b₀ ((G.map abnGateUnitary).prod *ᵥ φ b₀) b)
          (ftConcatSlice hqD x b) := by
  induction G with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, Function.update_eq_self]
  | cons g gs ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
        abnGateUnitary_liftConcatBlockGate_mulVec_prod]
      funext x
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases hb : b = b₀
      · subst hb; simp [Function.update_self, Matrix.mulVec_mulVec]
      · simp [Function.update_of_ne hb]

theorem abnLayerUnitary_tileConcatBlocks_mulVec_prod {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (F : Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L)))
    (φ : Fin (ftConcatR D L) → (ABNOut (ftConcatM L) → ℂ)) :
    abnLayerUnitary (tileConcatBlocks hqD F) *ᵥ
        (fun y => ∏ b, φ b (ftConcatSlice hqD y b)) =
      fun x => ∏ b : Fin (ftConcatR D L),
        (abnLayerUnitary (F b) *ᵥ φ b) (ftConcatSlice hqD x b) := by
  unfold tileConcatBlocks abnLayerUnitary
  have hrec : ∀ (R_list : List (Fin (ftConcatR D L))), R_list.Nodup →
      (((R_list.flatMap fun b => (F b).map (liftConcatBlockGate hqD b)).map
          abnGateUnitary).prod) *ᵥ (fun y => ∏ b, φ b (ftConcatSlice hqD y b)) =
        fun x => ∏ b : Fin (ftConcatR D L),
          (if b ∈ R_list then ((F b).map abnGateUnitary).prod *ᵥ φ b else φ b)
            (ftConcatSlice hqD x b) := by
    intro R_list
    induction R_list with
    | nil =>
        intro _
        simp only [List.flatMap_nil, List.map_nil, List.prod_nil, Matrix.one_mulVec,
          List.not_mem_nil, ↓reduceIte]
    | cons b₀ bs ih =>
        intro hnd
        obtain ⟨hnot_mem, hnd_bs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec,
          ih hnd_bs, prod_liftConcatBlockGate_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hb : b = b₀
        · subst hb; simp [Function.update_self, hnot_mem]
        · rw [Function.update_of_ne hb]
          by_cases hm : b ∈ bs
          · simp [hm, List.mem_cons_of_mem b₀ hm]
          · have hnm : b ∉ b₀ :: bs := by simp [hb, hm]
            simp [hm, hnm]
  rw [hrec (List.finRange (ftConcatR D L)) (List.nodup_finRange _)]
  funext x
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [List.mem_finRange b]

theorem abnCircuitRangeApply_tileConcatBlocks_prod {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (F : Fin D → Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L))) :
    ∀ (t₀ len : ℕ) (φ : Fin (ftConcatR D L) → (ABNOut (ftConcatM L) → ℂ)),
      abnCircuitRangeApply (fun ℓ => tileConcatBlocks hqD (F ℓ)) t₀ len
          (fun y => ∏ b, φ b (ftConcatSlice hqD y b)) =
        fun x => ∏ b : Fin (ftConcatR D L),
          abnCircuitRangeApply (fun ℓ => F ℓ b) t₀ len (φ b) (ftConcatSlice hqD x b)
  | _, 0, _ => rfl
  | t₀, len + 1, φ => by
      rw [abnCircuitRangeApply.eq_2, abnCircuitRangeApply_tileConcatBlocks_prod hqD F t₀ len φ]
      by_cases hlt : t₀ + len < D
      · simp only [hlt, ↓reduceDIte, abnLayerUnitary_tileConcatBlocks_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [abnCircuitRangeApply.eq_2]; simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        funext x
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [abnCircuitRangeApply.eq_2]; simp [hlt]

/-- Intra-block data/witness state `|ψ⟩_{localConcatDataIdx} ⊗ |ω⟩_{localConcatWitIdx} ⊗ |0⟩_{anc}`. -/
def localDataWitVec (L : ℕ) (dVec wVec : Qubits (Fin (ftConcatCodeLen L)) → ℂ) :
    ABNOut (ftConcatM L) → ℂ :=
  fun u =>
    if ∀ v : Fin (ftConcatM L),
        (∀ idx : Fin (ftConcatCodeLen L),
          v ≠ localConcatDataIdx L idx ∧ v ≠ localConcatWitIdx L idx) → u v = 0 then
      dVec (fun idx => u (localConcatDataIdx L idx)) *
        wVec (fun idx => u (localConcatWitIdx L idx))
    else 0

theorem embedBlockDataWitnessState_eq_blockProd {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (dataVec witVec : Fin (ftConcatR D L) → (Qubits (Fin (ftConcatCodeLen L)) → ℂ)) :
    embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD) dataVec witVec =
      fun x => ∏ b : Fin (ftConcatR D L),
        localDataWitVec L (dataVec b) (witVec b) (ftConcatSlice hqD x b) := by
  funext x
  unfold embedBlockDataWitnessState localDataWitVec
  have hiff :
      (∀ w : Fin (2 ^ D),
        (∀ (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)),
          w ≠ ftConcatDataWire hqD b i ∧ w ≠ ftConcatWitWire hqD b i) → x w = 0) ↔
      (∀ (b : Fin (ftConcatR D L)) (v : Fin (ftConcatM L)),
        (∀ idx : Fin (ftConcatCodeLen L),
          v ≠ localConcatDataIdx L idx ∧ v ≠ localConcatWitIdx L idx) →
        ftConcatSlice hqD x b v = 0) := by
    constructor
    · intro hanc b v hv
      dsimp [ftConcatSlice]
      apply hanc (ftConcatBlockWire hqD b v)
      intro b' idx
      constructor <;> intro heq
      · have heq' : ftConcatBlockEquiv hqD (b, v) =
            ftConcatBlockEquiv hqD (b', localConcatDataIdx L idx) := heq
        have hp := (ftConcatBlockEquiv hqD).injective heq'
        have hb : b = b' := (Prod.mk.inj hp).1
        subst hb
        exact (hv idx).1 (Prod.mk.inj hp).2
      · have heq' : ftConcatBlockEquiv hqD (b, v) =
            ftConcatBlockEquiv hqD (b', localConcatWitIdx L idx) := heq
        have hp := (ftConcatBlockEquiv hqD).injective heq'
        have hb : b = b' := (Prod.mk.inj hp).1
        subst hb
        exact (hv idx).2 (Prod.mk.inj hp).2
    · intro hblk w hw
      let p := (ftConcatBlockEquiv hqD).symm w
      have hw_eq : w = ftConcatBlockWire hqD p.1 p.2 :=
        ((ftConcatBlockEquiv hqD).apply_symm_apply w).symm
      rw [hw_eq]
      refine hblk p.1 p.2 fun idx => ⟨fun hd => (hw p.1 idx).1 ?_, fun hwit => (hw p.1 idx).2 ?_⟩
      · rw [hw_eq, hd]; rfl
      · rw [hw_eq, hwit]; rfl
  split_ifs with hanc
  · have hblk := hiff.1 hanc
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hb0 := hblk b
    split_ifs with hb
    · rfl
    · exact absurd hb0 hb
  · have hnot := mt hiff.2 hanc
    push Not at hnot
    rcases hnot with ⟨b₀, v₀, hv₀, hne₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
    have hn : ¬ (∀ v : Fin (ftConcatM L),
        (∀ idx : Fin (ftConcatCodeLen L),
          v ≠ localConcatDataIdx L idx ∧ v ≠ localConcatWitIdx L idx) →
        ftConcatSlice hqD x b₀ v = 0) := fun h => hne₀ (h v₀ hv₀)
    split_ifs with hb
    · exact absurd hb hn
    · rfl

theorem localDataWitVec_zero_eq_sum_basis (L : ℕ)
    (wVec : Qubits (Fin (ftConcatCodeLen L)) → ℂ) :
    localDataWitVec L (abnBasisKet 0) wVec =
      ∑ w : Qubits (Fin (ftConcatCodeLen L)),
        wVec w • abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w) := by
  funext u
  rw [Finset.sum_apply]
  unfold localDataWitVec
  split_ifs with hanc
  · let w₀ : Qubits (Fin (ftConcatCodeLen L)) := fun idx => u (localConcatWitIdx L idx)
    rw [Finset.sum_eq_single w₀]
    · simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet]
      by_cases hd0 : (fun idx : Fin (ftConcatCodeLen L) => u (localConcatDataIdx L idx)) = 0
      · have hu_eq : u = mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w₀ := by
          funext v
          unfold mkStrideDataWitBits
          by_cases hvd : v.1 < 3 ^ L * 9 ^ L
          · simp only [hvd, ↓reduceDIte]
            let idx : Fin (ftConcatCodeLen L) := ⟨v.1, hvd⟩
            have hv_eq : v = localConcatDataIdx L idx := Fin.ext rfl
            have hz := congrFun hd0 idx
            dsimp at hz
            rw [hv_eq, hz]
            split_ifs <;> rfl
          · simp only [hvd, ↓reduceDIte]
            by_cases hvw : ftConcatAncPerBlock L ≤ v.1
            · simp only [hvw, ↓reduceDIte]
              dsimp [w₀]; congr 1; ext; dsimp [localConcatWitIdx]; omega
            · simp only [hvw, ↓reduceDIte]
              apply hanc v
              intro idx
              refine ⟨fun h => hvd (by rw [h]; exact idx.2),
                      fun h => hvw (by rw [h]; exact anc_le_localConcatWitIdx L idx)⟩
        have hket : (if u = mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w₀
            then (1 : ℂ) else 0) = 1 := by simp [hu_eq]
        simp only [hd0, ↓reduceIte, hket]; ring
      · have hu_ne : u ≠ mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w₀ := by
          intro heq; apply hd0; funext idx
          rw [heq]; unfold mkStrideDataWitBits
          have hlt : (localConcatDataIdx L idx).1 < 3 ^ L * 9 ^ L := idx.2
          simp only [hlt, ↓reduceDIte]; split_ifs <;> rfl
        simp only [hd0, ↓reduceIte]
        simp only [hu_ne, ↓reduceIte]; ring
    · intro w _ hne
      have hu_ne : u ≠ mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w := by
        intro heq; apply hne; funext idx
        have h1 := congrFun heq (localConcatWitIdx L idx)
        rw [mkStrideDataWitBits_wit] at h1
        exact h1.symm
      simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hu_ne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ w₀) h
  · push Not at hanc
    rcases hanc with ⟨v₀, hv₀, hne₀⟩
    symm
    refine Finset.sum_eq_zero fun w _ => ?_
    have hu_ne : u ≠ mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w := by
      intro heq; apply hne₀; rw [heq]
      unfold mkStrideDataWitBits
      have hnot_d : ¬ (v₀.1 < 3 ^ L * 9 ^ L) := by
        intro hlt
        exact (hv₀ ⟨v₀.1, hlt⟩).1 (Fin.ext rfl)
      have hnot_w : ¬ (ftConcatAncPerBlock L ≤ v₀.1) := by
        intro hge
        have hv2 := v₀.2
        let idx : Fin (ftConcatCodeLen L) :=
          ⟨v₀.1 - ftConcatAncPerBlock L, by unfold ftConcatAncPerBlock at hge ⊢; omega⟩
        exact (hv₀ idx).2 (Fin.ext (by dsimp [localConcatWitIdx, idx]; omega))
      simp [hnot_d, hnot_w]
    simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hu_ne, ↓reduceIte, mul_zero]

theorem localDataWitVec_macroShorPhase_eq_localStridePhaseState (L : ℕ)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    localDataWitVec L (cssLogicalPhase (macroShorCode L) z)
        (fun w' => if w' = w then 1 else 0) =
      localStridePhaseState (Nat.add_zero L) z w := by
  funext u
  unfold localDataWitVec localStridePhaseState
  rw [Finset.sum_apply]
  split_ifs with hanc
  · dsimp only
    split_ifs with hw_eq
    · rw [mul_one]
      let α₀ : Fin (3 ^ L) → Qubits (Fin (9 ^ L)) := fun br sub =>
        u (localConcatDataIdx L (finProdFinEquiv (br, sub)))
      have hu_mk : mkStrideDataWitBits (Nat.add_zero L) α₀ w = u := by
        funext v
        unfold mkStrideDataWitBits
        by_cases hvd : v.1 < 3 ^ L * 9 ^ L
        · have hm1 : (v.1 % 9 ^ L) % 9 ^ 0 = 0 := Nat.mod_one _
          simp only [hvd, ↓reduceDIte, hm1, ↓reduceIte]
          dsimp [α₀]
          congr 1; ext; dsimp [localConcatDataIdx, finProdFinEquiv]
          have hdiv := Nat.div_add_mod v.1 (9 ^ L)
          rw [Nat.div_one]
          linarith
        · simp only [hvd, ↓reduceDIte]
          by_cases hvw : ftConcatAncPerBlock L ≤ v.1
          · simp only [hvw, ↓reduceDIte, ← hw_eq]
            congr 1; ext; dsimp [localConcatWitIdx]; omega
          · simp only [hvw, ↓reduceDIte]
            symm
            refine hanc v fun idx =>
              ⟨fun h => hvd (by rw [h]; exact idx.2),
               fun h => hvw (by rw [h]; exact anc_le_localConcatWitIdx L idx)⟩
      rw [Finset.sum_eq_single α₀]
      · have hk : abnBasisKet (mkStrideDataWitBits (Nat.add_zero L) α₀ w) u = 1 := by
          simp [abnBasisKet, hu_mk]
        rw [Pi.smul_apply, smul_eq_mul, hk, mul_one]
        exact cssLogicalPhase_macroShorCode L z
          (fun idx : Fin (3 ^ L * 9 ^ L) => u (localConcatDataIdx L idx))
      · intro α _ hne
        have hu_ne : u ≠ mkStrideDataWitBits (Nat.add_zero L) α w := by
          intro heq; apply hne; funext br sub
          have h1 := congrFun heq (localConcatDataIdx L (finProdFinEquiv (br, sub)))
          dsimp [α₀]; rw [h1]; unfold mkStrideDataWitBits
          have hpos : 0 < 9 ^ L := by positivity
          have hval : (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 =
              br.1 * 9 ^ L + sub.1 := by
            dsimp [localConcatDataIdx, finProdFinEquiv]; ring
          have hlt : (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 < 3 ^ L * 9 ^ L :=
            (finProdFinEquiv (br, sub)).2
          have hm1 : ((localConcatDataIdx L (finProdFinEquiv (br, sub))).1 % 9 ^ L) % 9 ^ 0 = 0 :=
            Nat.mod_one _
          have hd_br : (br.1 * 9 ^ L + sub.1) / 9 ^ L = br.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt sub.2, Nat.zero_add]
          have hm_sub : ((br.1 * 9 ^ L + sub.1) % 9 ^ L) / 9 ^ 0 = sub.1 := by
            rw [Nat.pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt sub.2]
          simp only [hlt, ↓reduceDIte, hm1, ↓reduceIte]
          congr 1
          · apply Fin.ext
            change br.1 = (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 / 9 ^ L
            rw [hval, hd_br]
          · apply Fin.ext
            change sub.1 = ((localConcatDataIdx L (finProdFinEquiv (br, sub))).1 % 9 ^ L) / 9 ^ 0
            rw [hval, hm_sub]
        simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hu_ne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ α₀) h
    · rw [mul_zero]
      symm
      refine Finset.sum_eq_zero fun α _ => ?_
      have hu_ne : u ≠ mkStrideDataWitBits (Nat.add_zero L) α w := by
        intro heq; apply hw_eq; funext idx
        rw [heq]
        exact mkStrideDataWitBits_wit (Nat.add_zero L) α w idx
      simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hu_ne, ↓reduceIte, mul_zero]
  · push Not at hanc
    rcases hanc with ⟨v₀, hv₀, hne₀⟩
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    have hu_ne : u ≠ mkStrideDataWitBits (Nat.add_zero L) α w := by
      intro heq; apply hne₀; rw [heq]
      unfold mkStrideDataWitBits
      have hnot_d : ¬ (v₀.1 < 3 ^ L * 9 ^ L) :=
        fun hlt => (hv₀ ⟨v₀.1, hlt⟩).1 (Fin.ext rfl)
      have hnot_w : ¬ (ftConcatAncPerBlock L ≤ v₀.1) := by
        intro hge
        have hv2 := v₀.2
        let idx : Fin (ftConcatCodeLen L) :=
          ⟨v₀.1 - ftConcatAncPerBlock L, by unfold ftConcatAncPerBlock at hge ⊢; omega⟩
        exact (hv₀ idx).2 (Fin.ext (by dsimp [localConcatWitIdx, idx]; omega))
      simp [hnot_d, hnot_w]
    simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hu_ne, ↓reduceIte, mul_zero]

theorem localDataWitVec_macroShorPhase_eq_sum_basis (L : ℕ)
    (z : Fin 2) (wVec : Qubits (Fin (ftConcatCodeLen L)) → ℂ) :
    localDataWitVec L (cssLogicalPhase (macroShorCode L) z) wVec =
      ∑ w : Qubits (Fin (ftConcatCodeLen L)),
        wVec w • localStridePhaseState (Nat.add_zero L) z w := by
  have hw_expand : ∀ w' : Qubits (Fin (ftConcatCodeLen L)),
      wVec w' = ∑ w : Qubits (Fin (ftConcatCodeLen L)),
        wVec w * (if w' = w then (1 : ℂ) else 0) := by
    intro w'
    rw [Finset.sum_eq_single w']
    · simp
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  funext u
  rw [Finset.sum_apply]
  simp_rw [← localDataWitVec_macroShorPhase_eq_localStridePhaseState, Pi.smul_apply, smul_eq_mul]
  unfold localDataWitVec
  split_ifs with hanc
  · rw [hw_expand (fun idx => u (localConcatWitIdx L idx)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  · simp only [mul_zero, Finset.sum_const_zero]

/-- **Global Clause-1 Prefix Preparation Theorem (`0 .. 6L + 1`):**
For every block-product witness vector `witVec`, `ftConcatVerifierLayersL` prepares
`⨂_b |+_L⟩_{ftConcatDataWire b} ⊗ ⨂_b |witVec b⟩_{ftConcatWitWire b} ⊗ |0⟩_{anc}` at `ℓMem = 6L + 1`. -/
theorem abnCircuitRangeApply_ftConcatVerifierLayersL_prefix {D L : ℕ}
    (inst : Bool) (hqD : ftConcatBlockExp L ≤ D) (hMem : 6 * L + 1 < D)
    (witVec : Fin (ftConcatR D L) → (Qubits (Fin (ftConcatCodeLen L)) → ℂ)) :
    abnCircuitRangeApply (ftConcatVerifierLayersL inst D L) 0 (6 * L + 1)
        (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
          (fun _ => abnBasisKet 0) witVec) =
      embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
        (fun _ => cssLogicalPhase (macroShorCode L) 0) witVec := by
  rw [embedBlockDataWitnessState_eq_blockProd, embedBlockDataWitnessState_eq_blockProd]
  have hft : ftConcatVerifierLayersL inst D L =
      fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin inst D L ℓ) := by
    funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
  rw [hft, abnCircuitRangeApply_tileConcatBlocks_prod]
  funext x
  refine Finset.prod_congr rfl fun b _ => ?_
  have hblk : abnCircuitRangeApply (localConcatLayersFin inst D L) 0 (6 * L + 1)
      (localDataWitVec L (abnBasisKet 0) (witVec b)) =
    localDataWitVec L (cssLogicalPhase (macroShorCode L) 0) (witVec b) := by
    rw [localDataWitVec_zero_eq_sum_basis, localDataWitVec_macroShorPhase_eq_sum_basis,
      abnCircuitRangeApply_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [abnCircuitRangeApply_smul, localConcat_prefix_basis inst hMem w]
  rw [hblk]

/-- **Global Clause-1 Populated-Witness Suffix Decoding Theorem (`6L + 4 .. D`):**
For every logical bit vector `z` and every computational-basis witness assignment `witBasis`,
`ftConcatVerifierLayersL` coherently decodes `⨂_b |±_L(z_b)⟩ ⊗ |witBasis b⟩` to a pure computational
basis ket `|y⟩` writing `z b` onto `ftConcatAccWire b` and all `3^L` `ftConcatRepWire b i` while
preserving `witBasis b i` on `ftConcatWitWire b i`. -/
theorem abnCircuitRangeApply_ftConcatVerifierLayersL_suffix {D L : ℕ}
    (inst : Bool) (hSched : 29 * L + 6 < D)
    (z : Fin (ftConcatR D L) → Fin 2)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    ∃ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (ftConcatVerifierLayersL inst D L) ((6 * L + 1) + 3)
          (D - ((6 * L + 1) + 3))
          (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
            (fun b => cssLogicalPhase (macroShorCode L) (z b))
            (fun b w => if w = witBasis b then 1 else 0)) =
        abnBasisKet y ∧
      (∀ b : Fin (ftConcatR D L), y (ftConcatAccWire hqD b) = z b) ∧
      (∀ (b : Fin (ftConcatR D L)) (i : Fin (3 ^ L)), y (ftConcatRepWire hqD b i) = z b) ∧
      (∀ (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)),
        y (ftConcatWitWire hqD b i) = witBasis b i) := by
  intro hqD
  rw [embedBlockDataWitnessState_eq_blockProd]
  have hft : ftConcatVerifierLayersL inst D L =
      fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin inst D L ℓ) := by
    funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
  rw [hft, abnCircuitRangeApply_tileConcatBlocks_prod]
  have hstart : (6 * L + 1) + 3 = 6 * L + 4 := by omega
  simp_rw [hstart, localDataWitVec_macroShorPhase_eq_localStridePhaseState]
  choose y_blk hy_eq hy_acc hy_rep hy_wit using
    fun b : Fin (ftConcatR D L) => localConcat_suffix_basis inst hSched (z b) (witBasis b)
  let y : ABNOut (2 ^ D) := (ftConcatOutEquiv hqD).symm y_blk
  have hy_slice : ∀ b : Fin (ftConcatR D L), ftConcatSlice hqD y b = y_blk b :=
    fun b => congrFun ((ftConcatOutEquiv hqD).apply_symm_apply y_blk) b
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · rw [abnBasisKet_eq_prod_ftConcatSlice hqD y]
    funext x
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [hy_eq b, hy_slice b]
  · intro b
    have hs := congrFun (hy_slice b) (localConcatAccIdx L)
    dsimp [ftConcatSlice, ftConcatAccWire] at hs ⊢
    exact hs.trans (hy_acc b)
  · intro b i
    have hs := congrFun (hy_slice b) (localConcatRepIdx L i)
    dsimp [ftConcatSlice, ftConcatRepWire] at hs ⊢
    exact hs.trans (hy_rep b i)
  · intro b i
    have hs := congrFun (hy_slice b) (localConcatWitIdx L i)
    dsimp [ftConcatSlice, ftConcatWitWire] at hs ⊢
    exact hs.trans (hy_wit b i)

/-! ## 5. Mid-Circuit Magic-Witness Coupling (`6L + 1 .. 6L + 4`) and Full `0 .. D` YES/NO Evolution -/

/-- Intra-block `m`-qubit tensor-power magic eigenstate witness `|μ_s⟩^{⊗ m}` (`s = 0` gives `+1`
eigenstate `|μ_+⟩^{⊗ m}`, `s = 1` gives `-1` eigenstate `|μ_-⟩^{⊗ m}`). -/
def magicBlockWitnessVec (L : ℕ) (s : Fin 2) :
    Qubits (Fin (ftConcatCodeLen L)) → ℂ :=
  fun w => ∏ idx : Fin (ftConcatCodeLen L), magicEigenVec s (w idx)

theorem isUnitVec_magicBlockWitnessVec (L : ℕ) (s : Fin 2) :
    IsUnitVec (magicBlockWitnessVec L s) := by
  unfold IsUnitVec magicBlockWitnessVec
  have hnorm : ∀ w : Qubits (Fin (ftConcatCodeLen L)),
      ‖∏ idx : Fin (ftConcatCodeLen L), magicEigenVec s (w idx)‖ ^ 2 =
        ∏ idx : Fin (ftConcatCodeLen L), ‖magicEigenVec s (w idx)‖ ^ 2 := by
    intro w
    rw [norm_prod, ← Finset.prod_pow]
  simp_rw [hnorm]
  change (∑ w : Fin (ftConcatCodeLen L) → Fin 2,
      ∏ idx : Fin (ftConcatCodeLen L), ‖magicEigenVec s (w idx)‖ ^ 2) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin (ftConcatCodeLen L)) (b : Fin 2) =>
    ‖magicEigenVec s b‖ ^ 2)]
  have h1 := isUnitVec_magicEigenVec s
  unfold IsUnitVec at h1
  exact Finset.prod_eq_one fun _ _ => h1

theorem dotProduct_magicEigenVec_one_zero :
    star (magicEigenVec 1) ⬝ᵥ magicEigenVec 0 = 0 := by
  rw [dotProduct, Fin.sum_univ_two]
  have hm00 : magicEigenVec 0 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
  have hm10 : magicEigenVec 1 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
  have hm01 : magicEigenVec 0 1 = (1 + Complex.I) / 2 := by unfold magicEigenVec; simp
  have hm11 : magicEigenVec 1 1 = -((1 + Complex.I) / 2) := by unfold magicEigenVec; simp
  simp only [Pi.star_apply, hm00, hm10, hm01, hm11]
  have hstar_sqrt : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hr
  have hstar_I : star (-((1 + Complex.I) / 2)) = -((1 - Complex.I) / 2) := by
    simp; ring
  rw [hstar_sqrt, hsq, hstar_I]
  calc
    (1 / 2 : ℂ) + -((1 - Complex.I) / 2) * ((1 + Complex.I) / 2)
      = (1 / 2 : ℂ) - ((1 - Complex.I ^ 2) / 4) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

theorem dotProduct_magicBlockWitnessVec_one_zero (L : ℕ) :
    star (magicBlockWitnessVec L 1) ⬝ᵥ magicBlockWitnessVec L 0 = 0 := by
  rw [dotProduct]
  have hpt : ∀ w : Qubits (Fin (ftConcatCodeLen L)),
      (star (magicBlockWitnessVec L 1)) w * magicBlockWitnessVec L 0 w =
        ∏ idx : Fin (ftConcatCodeLen L),
          (star (magicEigenVec 1 (w idx)) * magicEigenVec 0 (w idx)) := by
    intro w
    simp only [Pi.star_apply, magicBlockWitnessVec, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  change (∑ w : Fin (ftConcatCodeLen L) → Fin 2,
      ∏ idx : Fin (ftConcatCodeLen L),
        (star (magicEigenVec 1 (w idx)) * magicEigenVec 0 (w idx))) = 0
  rw [← Fintype.prod_sum (fun (_ : Fin (ftConcatCodeLen L)) (b : Fin 2) =>
    star (magicEigenVec 1 b) * magicEigenVec 0 b)]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, ftConcatCodeLen_pos L⟩) ?_
  exact dotProduct_magicEigenVec_one_zero

/-- On `inst = false` (NO), stages `6L + 1`, `6L + 2`, `6L + 3` act as the exact identity on every
single-block state `ξ`. -/
theorem localConcat_mid_false {D L : ℕ} (hMid : (6 * L + 1) + 3 ≤ D)
    (ξ : ABNOut (ftConcatM L) → ℂ) :
    abnCircuitRangeApply (localConcatLayersFin false D L) (6 * L + 1) 3 ξ = ξ := by
  have h3 : (3 : ℕ) = 1 + (1 + 1) := rfl
  rw [h3, abnCircuitRangeApply_add, abnCircuitRangeApply_add]
  have hlt1 : 6 * L + 1 < D := by omega
  have hlt2 : (6 * L + 1) + 1 < D := by omega
  have hlt3 : ((6 * L + 1) + 1) + 1 < D := by omega
  rw [abnCircuitRangeApply_one _ hlt1,
      abnCircuitRangeApply_one _ hlt2,
      abnCircuitRangeApply_one _ hlt3]
  have hl1 : localConcatLayersFin false D L ⟨6 * L + 1, hlt1⟩ = dataDummyIdleLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (6 * L + 1 = 0) := by omega
    have a2 : ¬ (6 * L + 1 ≤ 6 * L) := by omega
    simp only [a1, a2, ↓reduceDIte]
  have hl2 : localConcatLayersFin false D L ⟨(6 * L + 1) + 1, hlt2⟩ =
      magicWitnessCouplingLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ ((6 * L + 1) + 1 = 0) := by omega
    have a2 : ¬ ((6 * L + 1) + 1 ≤ 6 * L) := by omega
    have a3 : ¬ ((6 * L + 1) + 1 = 6 * L + 1) := by omega
    have a4 : (6 * L + 1) + 1 = 6 * L + 2 := by omega
    simp only [a1, a2, a3, a4, ↓reduceDIte]
  have hl3 : localConcatLayersFin false D L ⟨((6 * L + 1) + 1) + 1, hlt3⟩ =
      magicWitnessCouplingLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (((6 * L + 1) + 1) + 1 = 0) := by omega
    have a2 : ¬ (((6 * L + 1) + 1) + 1 ≤ 6 * L) := by omega
    have a3 : ¬ (((6 * L + 1) + 1) + 1 = 6 * L + 1) := by omega
    have a4 : ¬ (((6 * L + 1) + 1) + 1 = 6 * L + 2) := by omega
    have a5 : ((6 * L + 1) + 1) + 1 = 6 * L + 3 := by omega
    simp only [a1, a2, a3, a4, a5, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  rw [hl1, hl2, hl3,
    abnLayerUnitary_eq_one_of_all_U_eq_one _ (dataDummyIdleLayer_U_eq_one L),
    Matrix.one_mulVec, Matrix.mulVec_mulVec,
    abnLayerUnitary_magicWitnessCouplingLayer_sq L, Matrix.one_mulVec]

/-- Product wire assignment placing `qubitKet (c idx)` on `localConcatDataIdx L idx`, `f idx` on
`localConcatWitIdx L idx`, and `qubitKet 0` elsewhere. -/
def mkCodeMagicProdVec (L : ℕ) (c : Qubits (Fin (ftConcatCodeLen L)))
    (f : Fin (ftConcatCodeLen L) → (Fin 2 → ℂ)) : Fin (ftConcatM L) → (Fin 2 → ℂ) :=
  fun u =>
    if hd : u.1 < ftConcatCodeLen L then
      qubitKet (c ⟨u.1, hd⟩)
    else if hw : ftConcatAncPerBlock L ≤ u.1 then
      f ⟨u.1 - ftConcatAncPerBlock L, by
        have hu := u.2; unfold ftConcatAncPerBlock at hw ⊢; omega⟩
    else qubitKet 0

theorem mkCodeMagicProdVec_data (L : ℕ) (c : Qubits (Fin (ftConcatCodeLen L)))
    (f : Fin (ftConcatCodeLen L) → (Fin 2 → ℂ)) (idx : Fin (ftConcatCodeLen L)) :
    mkCodeMagicProdVec L c f (localConcatDataIdx L idx) = qubitKet (c idx) := by
  unfold mkCodeMagicProdVec
  have hd : (localConcatDataIdx L idx).1 < ftConcatCodeLen L := idx.2
  simp only [hd, ↓reduceDIte]
  rfl

theorem mkCodeMagicProdVec_wit (L : ℕ) (c : Qubits (Fin (ftConcatCodeLen L)))
    (f : Fin (ftConcatCodeLen L) → (Fin 2 → ℂ)) (idx : Fin (ftConcatCodeLen L)) :
    mkCodeMagicProdVec L c f (localConcatWitIdx L idx) = f idx := by
  unfold mkCodeMagicProdVec
  have hge := anc_le_localConcatWitIdx L idx
  have hnot_d : ¬ ((localConcatWitIdx L idx).1 < ftConcatCodeLen L) := by
    have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
    have h2 := four_sixtyFour_le_ftConcatAncPerBlock L
    omega
  simp only [hnot_d, ↓reduceDIte, hge]
  congr 1; ext; dsimp [localConcatWitIdx]; omega

theorem mkCodeMagicProdVec_other (L : ℕ) (c : Qubits (Fin (ftConcatCodeLen L)))
    (f : Fin (ftConcatCodeLen L) → (Fin 2 → ℂ)) {u : Fin (ftConcatM L)}
    (hne : ∀ idx : Fin (ftConcatCodeLen L),
      u ≠ localConcatDataIdx L idx ∧ u ≠ localConcatWitIdx L idx) :
    mkCodeMagicProdVec L c f u = qubitKet 0 := by
  unfold mkCodeMagicProdVec
  have hnot_d : ¬ (u.1 < ftConcatCodeLen L) :=
    fun hd => (hne ⟨u.1, hd⟩).1 (Fin.ext rfl)
  have hnot_w : ¬ (ftConcatAncPerBlock L ≤ u.1) := by
    intro hw
    have hu2 := u.2
    let idx : Fin (ftConcatCodeLen L) :=
      ⟨u.1 - ftConcatAncPerBlock L, by unfold ftConcatAncPerBlock at hw ⊢; omega⟩
    exact (hne idx).2 (Fin.ext (by dsimp [localConcatWitIdx, idx]; omega))
  simp only [hnot_d, hnot_w, ↓reduceDIte]

theorem localDataWitVec_prod_eq_sum_mkCodeMagicProdVec (L : ℕ)
    (dVec : Qubits (Fin (ftConcatCodeLen L)) → ℂ)
    (f : Fin (ftConcatCodeLen L) → (Fin 2 → ℂ)) :
    localDataWitVec L dVec (fun w => ∏ idx : Fin (ftConcatCodeLen L), f idx (w idx)) =
      ∑ c : Qubits (Fin (ftConcatCodeLen L)),
        dVec c • prodQubitVec (mkCodeMagicProdVec L c f) := by
  funext u
  rw [Finset.sum_apply]
  unfold localDataWitVec
  split_ifs with hanc
  · let c₀ : Qubits (Fin (ftConcatCodeLen L)) := fun idx => u (localConcatDataIdx L idx)
    rw [Finset.sum_eq_single c₀]
    · simp only [Pi.smul_apply, smul_eq_mul]
      congr 1
      unfold prodQubitVec
      have hdisj : Disjoint (Finset.univ.image (localConcatDataIdx L))
          (Finset.univ.image (localConcatWitIdx L)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.1 hv1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.1 hv2 with ⟨i₂, _, heq⟩
        exact localConcatDataIdx_ne_wit L i₁ i₂ heq.symm
      have hsub : (Finset.univ.image (localConcatDataIdx L) ∪
          Finset.univ.image (localConcatWitIdx L)) ⊆
          (Finset.univ : Finset (Fin (ftConcatM L))) := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_union hdisj,
          Finset.prod_image (fun i₁ _ i₂ _ h => injective_localConcatDataIdx L h),
          Finset.prod_image (fun i₁ _ i₂ _ h => injective_localConcatWitIdx L h)]
        have hdata_one : (∏ idx : Fin (ftConcatCodeLen L),
            mkCodeMagicProdVec L c₀ f (localConcatDataIdx L idx)
              (u (localConcatDataIdx L idx))) = 1 := by
          refine Finset.prod_eq_one fun idx _ => ?_
          rw [mkCodeMagicProdVec_data]
          dsimp [c₀]; simp [qubitKet]
        rw [hdata_one, one_mul]
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [mkCodeMagicProdVec_wit]
      · intro v _ hnot
        have hne : ∀ idx : Fin (ftConcatCodeLen L),
            v ≠ localConcatDataIdx L idx ∧ v ≠ localConcatWitIdx L idx := by
          intro idx
          refine ⟨fun h => hnot (Finset.mem_union_left _
                    (Finset.mem_image.2 ⟨idx, Finset.mem_univ _, h.symm⟩)),
                  fun h => hnot (Finset.mem_union_right _
                    (Finset.mem_image.2 ⟨idx, Finset.mem_univ _, h.symm⟩))⟩
        rw [mkCodeMagicProdVec_other L c₀ f hne, hanc v hne]
        simp [qubitKet]
    · intro c _ hne
      have hex : ∃ idx₀ : Fin (ftConcatCodeLen L), c idx₀ ≠ u (localConcatDataIdx L idx₀) := by
        by_contra hall; push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨idx₀, hidx₀⟩
      have hzero : prodQubitVec (mkCodeMagicProdVec L c f) u = 0 := by
        unfold prodQubitVec
        refine Finset.prod_eq_zero (Finset.mem_univ (localConcatDataIdx L idx₀)) ?_
        rw [mkCodeMagicProdVec_data]
        simp [qubitKet, Ne.symm hidx₀]
      simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · push Not at hanc
    rcases hanc with ⟨v₀, hv₀, hne₀⟩
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    have hzero : prodQubitVec (mkCodeMagicProdVec L c f) u = 0 := by
      unfold prodQubitVec
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      rw [mkCodeMagicProdVec_other L c f hv₀]
      simp [qubitKet, hne₀]
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero]

theorem abnLayerUnitary_magicWitnessCouplingLayer_mulVec_mkCodeMagicProdVec (L : ℕ)
    (c : Qubits (Fin (ftConcatCodeLen L))) (s : Fin 2) :
    abnLayerUnitary (magicWitnessCouplingLayer L) *ᵥ
        prodQubitVec (mkCodeMagicProdVec L c (fun _ => magicEigenVec s)) =
      (∏ idx : Fin (ftConcatCodeLen L),
        (if c idx = 1 ∧ s = 1 then (-1 : ℂ) else 1)) •
        prodQubitVec (mkCodeMagicProdVec L c (fun _ => magicEigenVec s)) := by
  let bCtrl : Fin (ftConcatM L) → Fin 2 :=
    fun u => if hd : u.1 < ftConcatCodeLen L then c ⟨u.1, hd⟩ else 0
  unfold magicWitnessCouplingLayer
  rw [abnLayerUnitary_padDisjointGates,
    abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec magicRefl1Q bCtrl
      (magicWitnessPairs L) (magicWitnessPairs_ne L) (magicWitnessPairs_nodup_flat L)
      (mkCodeMagicProdVec L c (fun _ => magicEigenVec s))]
  · have hnd_snd := nodup_map_snd_of_nodup_flat (magicWitnessPairs_nodup_flat L)
    have hupd : applyCtrlUpdates magicRefl1Q bCtrl (magicWitnessPairs L)
        (mkCodeMagicProdVec L c (fun _ => magicEigenVec s)) =
      mkCodeMagicProdVec L c (fun idx =>
        (if c idx = 1 ∧ s = 1 then (-1 : ℂ) else 1) • magicEigenVec s) := by
      funext u
      by_cases hw : ∃ idx : Fin (ftConcatCodeLen L), u = localConcatWitIdx L idx
      · rcases hw with ⟨idx, rfl⟩
        have hm : (localConcatDataIdx L idx, localConcatWitIdx L idx) ∈ magicWitnessPairs L := by
          unfold magicWitnessPairs
          exact List.mem_map.2 ⟨idx, List.mem_finRange idx, rfl⟩
        have hup := applyCtrlUpdates_targ_of_nodup magicRefl1Q bCtrl (magicWitnessPairs L)
          (mkCodeMagicProdVec L c (fun _ => magicEigenVec s)) hnd_snd _ hm
        dsimp only at hup
        rw [hup, mkCodeMagicProdVec_wit, mkCodeMagicProdVec_wit]
        have hb : bCtrl (localConcatDataIdx L idx) = c idx := by
          have hd : (localConcatDataIdx L idx).1 < ftConcatCodeLen L := idx.2
          dsimp [bCtrl]; simp only [hd, ↓reduceDIte]; rfl
        rw [hb, condMat_magicRefl1Q_mulVec_magicEigenVec]
      · push Not at hw
        rw [applyCtrlUpdates_of_not_targ]
        · unfold mkCodeMagicProdVec
          by_cases hd : u.1 < ftConcatCodeLen L
          · simp only [hd, ↓reduceDIte]
          · simp only [hd, ↓reduceDIte]
            by_cases hge : ftConcatAncPerBlock L ≤ u.1
            · exfalso
              have hu2 := u.2
              let idx : Fin (ftConcatCodeLen L) :=
                ⟨u.1 - ftConcatAncPerBlock L, by unfold ftConcatAncPerBlock at hge ⊢; omega⟩
              exact hw idx (Fin.ext (by dsimp [localConcatWitIdx, idx]; omega))
            · simp only [hge, ↓reduceDIte]
        · intro p hp
          unfold magicWitnessPairs at hp
          rw [List.mem_map] at hp
          rcases hp with ⟨idx, _, rfl⟩
          exact hw idx
    rw [hupd]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, prodQubitVec]
    have hsub : (Finset.univ.image (localConcatWitIdx L)) ⊆
        (Finset.univ : Finset (Fin (ftConcatM L))) := Finset.subset_univ _
    have hcompl : ∀ u ∈ Finset.univ \ Finset.univ.image (localConcatWitIdx L),
        mkCodeMagicProdVec L c
          (fun idx => (if c idx = 1 ∧ s = 1 then (-1 : ℂ) else 1) • magicEigenVec s) u (x u) =
        mkCodeMagicProdVec L c (fun _ => magicEigenVec s) u (x u) := by
      intro u hu
      have hnot := (Finset.mem_sdiff.1 hu).2
      unfold mkCodeMagicProdVec
      by_cases hd : u.1 < ftConcatCodeLen L
      · simp only [hd, ↓reduceDIte]
      · simp only [hd, ↓reduceDIte]
        by_cases hge : ftConcatAncPerBlock L ≤ u.1
        · exfalso
          have hu2 := u.2
          let idx : Fin (ftConcatCodeLen L) :=
            ⟨u.1 - ftConcatAncPerBlock L, by unfold ftConcatAncPerBlock at hge ⊢; omega⟩
          apply hnot
          exact Finset.mem_image.2 ⟨idx, Finset.mem_univ _,
            Fin.ext (by dsimp [localConcatWitIdx, idx]; omega)⟩
        · simp only [hge, ↓reduceDIte]
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub,
      Finset.prod_congr rfl hcompl,
      Finset.prod_image (fun i₁ _ i₂ _ h => injective_localConcatWitIdx L h),
      Finset.prod_image (fun i₁ _ i₂ _ h => injective_localConcatWitIdx L h)]
    simp_rw [mkCodeMagicProdVec_wit, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    ring
  · intro p hp
    unfold magicWitnessPairs at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨idx, _, rfl⟩
    rw [mkCodeMagicProdVec_data]
    have hd : (localConcatDataIdx L idx).1 < ftConcatCodeLen L := idx.2
    dsimp [bCtrl]; simp only [hd, ↓reduceDIte]; rfl

theorem prod_bitSign_mul_cssLogicalPhase_macroShorCode_zero (L : ℕ)
    (c : Qubits (Fin (ftConcatCodeLen L))) :
    (∏ idx : Fin (ftConcatCodeLen L), (if c idx = 0 then (1 : ℂ) else -1)) *
      cssLogicalPhase (macroShorCode L) 0 c =
    cssLogicalPhase (macroShorCode L) 1 c := by
  unfold ftConcatCodeLen at c ⊢
  rw [cssLogicalPhase_macroShorCode L 0 c, cssLogicalPhase_macroShorCode L 1 c]
  have hprod : (∏ idx : Fin (3 ^ L * 9 ^ L), (if c idx = 0 then (1 : ℂ) else -1)) =
      ∏ br : Fin (3 ^ L), ∏ sub : Fin (9 ^ L),
        (if cssBlockSlice c br sub = 0 then (1 : ℂ) else -1) := by
    rw [← Equiv.prod_comp finProdFinEquiv (fun idx => if c idx = 0 then (1 : ℂ) else -1),
      Fintype.prod_prod_type]
    rfl
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun br _ => ?_
  exact prod_bitSign_mul_cssLogicalPhase_zero L (cssBlockSlice c br)

/-- On `inst = true` (YES), stages `6L + 1`, `6L + 2`, `6L + 3` map `|+_L⟩ ⊗ |μ_s⟩^{⊗ m}` to
`|±_L(s)⟩ ⊗ |μ_s⟩^{⊗ m}` (`s = 0` keeps `|+_L⟩`; `s = 1` flips to `|-_L⟩`). -/
theorem localConcat_mid_true_magic {D L : ℕ} (hMid : (6 * L + 1) + 3 ≤ D) (s : Fin 2) :
    abnCircuitRangeApply (localConcatLayersFin true D L) (6 * L + 1) 3
        (localDataWitVec L (cssLogicalPhase (macroShorCode L) 0) (magicBlockWitnessVec L s)) =
      localDataWitVec L (cssLogicalPhase (macroShorCode L) s) (magicBlockWitnessVec L s) := by
  have h3 : (3 : ℕ) = 1 + (1 + 1) := rfl
  rw [h3, abnCircuitRangeApply_add, abnCircuitRangeApply_add]
  have hlt1 : 6 * L + 1 < D := by omega
  have hlt2 : (6 * L + 1) + 1 < D := by omega
  have hlt3 : ((6 * L + 1) + 1) + 1 < D := by omega
  rw [abnCircuitRangeApply_one _ hlt1,
      abnCircuitRangeApply_one _ hlt2,
      abnCircuitRangeApply_one _ hlt3]
  have hl1 : localConcatLayersFin true D L ⟨6 * L + 1, hlt1⟩ = dataDummyIdleLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (6 * L + 1 = 0) := by omega
    have a2 : ¬ (6 * L + 1 ≤ 6 * L) := by omega
    simp only [a1, a2, ↓reduceDIte]
  have hl2 : localConcatLayersFin true D L ⟨(6 * L + 1) + 1, hlt2⟩ =
      magicWitnessCouplingLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ ((6 * L + 1) + 1 = 0) := by omega
    have a2 : ¬ ((6 * L + 1) + 1 ≤ 6 * L) := by omega
    have a3 : ¬ ((6 * L + 1) + 1 = 6 * L + 1) := by omega
    have a4 : (6 * L + 1) + 1 = 6 * L + 2 := by omega
    simp only [a1, a2, a3, a4, ↓reduceDIte]
  have hl3 : localConcatLayersFin true D L ⟨((6 * L + 1) + 1) + 1, hlt3⟩ =
      padDisjointGates (ftConcatM L) [] := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (((6 * L + 1) + 1) + 1 = 0) := by omega
    have a2 : ¬ (((6 * L + 1) + 1) + 1 ≤ 6 * L) := by omega
    have a3 : ¬ (((6 * L + 1) + 1) + 1 = 6 * L + 1) := by omega
    have a4 : ¬ (((6 * L + 1) + 1) + 1 = 6 * L + 2) := by omega
    have a5 : ((6 * L + 1) + 1) + 1 = 6 * L + 3 := by omega
    simp only [a1, a2, a3, a4, a5, ↓reduceDIte, ↓reduceIte]
  rw [hl1, hl2, hl3,
    abnLayerUnitary_eq_one_of_all_U_eq_one _ (dataDummyIdleLayer_U_eq_one L),
    Matrix.one_mulVec,
    abnLayerUnitary_eq_one_of_all_U_eq_one _ (padDisjointGates_nil_U_eq_one _),
    Matrix.one_mulVec]
  unfold magicBlockWitnessVec
  rw [localDataWitVec_prod_eq_sum_mkCodeMagicProdVec,
    localDataWitVec_prod_eq_sum_mkCodeMagicProdVec]
  have hlin : abnLayerUnitary (magicWitnessCouplingLayer L) *ᵥ
      (∑ c : Qubits (Fin (ftConcatCodeLen L)),
        cssLogicalPhase (macroShorCode L) 0 c •
          prodQubitVec (mkCodeMagicProdVec L c (fun _ => magicEigenVec s))) =
    ∑ c : Qubits (Fin (ftConcatCodeLen L)),
      cssLogicalPhase (macroShorCode L) 0 c •
        (abnLayerUnitary (magicWitnessCouplingLayer L) *ᵥ
          prodQubitVec (mkCodeMagicProdVec L c (fun _ => magicEigenVec s))) := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun y _ => by ring
  refine hlin.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [abnLayerUnitary_magicWitnessCouplingLayer_mulVec_mkCodeMagicProdVec, smul_smul]
  congr 1
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · have h1 : (∏ idx : Fin (ftConcatCodeLen L),
        (if c idx = 1 ∧ (0 : Fin 2) = 1 then (-1 : ℂ) else 1)) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    rw [h1, mul_one]; rfl
  · have h1 : (∏ idx : Fin (ftConcatCodeLen L),
        (if c idx = 1 ∧ (1 : Fin 2) = 1 then (-1 : ℂ) else 1)) =
      ∏ idx : Fin (ftConcatCodeLen L), (if c idx = 0 then (1 : ℂ) else -1) := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      rcases fin2_eq_zero_or_one (c idx) with h0 | h0
      · simp [h0]
      · simp [h0]
    rw [h1, mul_comm]
    exact prod_bitSign_mul_cssLogicalPhase_macroShorCode_zero L c

/-- **Single-Block Full `0 .. D` NO Basis Evolution:**
On `inst = false`, every initialized block with computational-basis witness `w` evolves across all
`D` layers to a pure computational basis ket `|y⟩` with `accIdx = 0`, `repIdx br = 0`, and
`witIdx idx = w idx`. -/
theorem localConcat_full_false_basis {D L : ℕ} (hSched : 29 * L + 6 < D)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    ∃ y : ABNOut (ftConcatM L),
      abnCircuitRangeApply (localConcatLayersFin false D L) 0 D
          (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) =
        abnBasisKet y ∧
      y (localConcatAccIdx L) = 0 ∧
      (∀ br : Fin (3 ^ L), y (localConcatRepIdx L br) = 0) ∧
      (∀ idx : Fin (ftConcatCodeLen L), y (localConcatWitIdx L idx) = w idx) := by
  have hsplit_app :
      abnCircuitRangeApply (localConcatLayersFin false D L) 0 D
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) =
      abnCircuitRangeApply (localConcatLayersFin false D L) 0
        ((6 * L + 1) + (3 + (D - (6 * L + 4))))
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) := by
    congr 1; omega
  rw [hsplit_app, abnCircuitRangeApply_add,
    localConcat_prefix_basis false (by omega) w,
    Nat.zero_add, abnCircuitRangeApply_add,
    localConcat_mid_false (by omega)]
  have hbase : (6 * L + 1) + 3 = 6 * L + 4 := by omega
  rw [hbase]
  exact localConcat_suffix_basis false hSched 0 w

/-- **Global Full `0 .. D` NO Basis Evolution:**
For every computational-basis witness assignment `witBasis`, `ftConcatVerifierLayersL false D L`
maps `|0^a⟩ ⊗ |witBasis⟩` across `0 .. D` to a single computational basis ket `|y⟩` with
`y (accWire b) = 0`, `y (repWire b i) = 0`, and `y (witWire b i) = witBasis b i`. -/
theorem abnCircuitRangeApply_ftConcatVerifierLayersL_full_false_basis {D L : ℕ}
    (hSched : 29 * L + 6 < D)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    ∃ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 D
          (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
            (fun _ => abnBasisKet 0)
            (fun b w => if w = witBasis b then 1 else 0)) =
        abnBasisKet y ∧
      (∀ b : Fin (ftConcatR D L), y (ftConcatAccWire hqD b) = 0) ∧
      (∀ (b : Fin (ftConcatR D L)) (i : Fin (3 ^ L)), y (ftConcatRepWire hqD b i) = 0) ∧
      (∀ (b : Fin (ftConcatR D L)) (i : Fin (ftConcatCodeLen L)),
        y (ftConcatWitWire hqD b i) = witBasis b i) := by
  intro hqD
  have hsplit_app :
      abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0 D =
      abnCircuitRangeApply (ftConcatVerifierLayersL false D L) 0
        ((6 * L + 1) + (3 + (D - ((6 * L + 1) + 3)))) := by
    congr 1; omega
  rw [hsplit_app, abnCircuitRangeApply_add,
    abnCircuitRangeApply_ftConcatVerifierLayersL_prefix false hqD (by omega),
    Nat.zero_add, abnCircuitRangeApply_add]
  have hmid :
      abnCircuitRangeApply (ftConcatVerifierLayersL false D L) (6 * L + 1) 3
        (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
          (fun _ => cssLogicalPhase (macroShorCode L) 0)
          (fun b w => if w = witBasis b then 1 else 0)) =
      embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
        (fun _ => cssLogicalPhase (macroShorCode L) 0)
        (fun b w => if w = witBasis b then 1 else 0) := by
    rw [embedBlockDataWitnessState_eq_blockProd]
    have hft : ftConcatVerifierLayersL false D L =
        fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin false D L ℓ) := by
      funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
    rw [hft, abnCircuitRangeApply_tileConcatBlocks_prod]
    funext x
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [localConcat_mid_false (by omega)]
  rw [hmid]
  exact abnCircuitRangeApply_ftConcatVerifierLayersL_suffix false hSched (fun _ => 0) witBasis

/-- **Global Full `0 .. D` YES Magic-Eigenstate Support Theorem:**
On `inst = true`, initializing every block's witness to `magicBlockWitnessVec L s` (`s ∈ {0, 1}`)
produces a noiseless output vector supported exclusively on bitstrings `y` with
`y (ftConcatAccWire b) = s` and `y (ftConcatRepWire b i) = s` across all blocks `b` and branches `i`. -/
theorem abnCircuitRangeApply_ftConcatVerifierLayersL_full_true_magic_support {D L : ℕ}
    (hSched : 29 * L + 6 < D) (s : Fin 2) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    ∀ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (ftConcatVerifierLayersL true D L) 0 D
          (embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
            (fun _ => abnBasisKet 0) (fun _ => magicBlockWitnessVec L s)) y ≠ 0 →
      (∀ b : Fin (ftConcatR D L), y (ftConcatAccWire hqD b) = s) ∧
      (∀ (b : Fin (ftConcatR D L)) (i : Fin (3 ^ L)), y (ftConcatRepWire hqD b i) = s) := by
  intro hqD
  have hft : ftConcatVerifierLayersL true D L =
      fun ℓ => tileConcatBlocks hqD (fun _ => localConcatLayersFin true D L ℓ) := by
    funext ℓ; unfold ftConcatVerifierLayersL localConcatLayersFin; simp [hqD]
  intro y hy_ne
  rw [embedBlockDataWitnessState_eq_blockProd, hft,
    abnCircuitRangeApply_tileConcatBlocks_prod] at hy_ne
  have hblk_ne : ∀ b : Fin (ftConcatR D L),
      abnCircuitRangeApply (localConcatLayersFin true D L) 0 D
        (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s))
        (ftConcatSlice hqD y b) ≠ 0 := by
    intro b hb0
    exact hy_ne (Finset.prod_eq_zero (Finset.mem_univ b) hb0)
  have hblk_evo :
      abnCircuitRangeApply (localConcatLayersFin true D L) 0 D
        (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)) =
      ∑ w : Qubits (Fin (ftConcatCodeLen L)),
        magicBlockWitnessVec L s w •
          abnCircuitRangeApply (localConcatLayersFin true D L) (6 * L + 4) (D - (6 * L + 4))
            (localStridePhaseState (Nat.add_zero L) s w) := by
    have hsplit_app :
        abnCircuitRangeApply (localConcatLayersFin true D L) 0 D =
        abnCircuitRangeApply (localConcatLayersFin true D L) 0
          ((6 * L + 1) + (3 + (D - (6 * L + 4)))) := by
      congr 1; omega
    rw [hsplit_app, abnCircuitRangeApply_add]
    have hpref :
        abnCircuitRangeApply (localConcatLayersFin true D L) 0 (6 * L + 1)
          (localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L s)) =
        localDataWitVec L (cssLogicalPhase (macroShorCode L) 0) (magicBlockWitnessVec L s) := by
      rw [localDataWitVec_zero_eq_sum_basis, localDataWitVec_macroShorPhase_eq_sum_basis,
        abnCircuitRangeApply_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [abnCircuitRangeApply_smul, localConcat_prefix_basis true (by omega) w]
    rw [hpref, Nat.zero_add, abnCircuitRangeApply_add,
      localConcat_mid_true_magic (by omega) s]
    have hbase : (6 * L + 1) + 3 = 6 * L + 4 := by omega
    rw [hbase, localDataWitVec_macroShorPhase_eq_sum_basis, abnCircuitRangeApply_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [abnCircuitRangeApply_smul]
  have hslice : ∀ b : Fin (ftConcatR D L),
      ftConcatSlice hqD y b (localConcatAccIdx L) = s ∧
      ∀ i : Fin (3 ^ L), ftConcatSlice hqD y b (localConcatRepIdx L i) = s := by
    intro b
    have hne := hblk_ne b
    rw [hblk_evo, Finset.sum_apply] at hne
    obtain ⟨w, _, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rcases localConcat_suffix_basis true hSched s w with ⟨y₀, hy₀, hacc, hrep, _⟩
    rw [hy₀, Pi.smul_apply, smul_eq_mul, abnBasisKet] at hw_ne
    have hyeq : ftConcatSlice hqD y b = y₀ := by
      by_contra hney
      simp [hney] at hw_ne
    rw [hyeq]
    exact ⟨hacc, hrep⟩
  exact ⟨fun b => (hslice b).1, fun b i => (hslice b).2 i⟩

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
