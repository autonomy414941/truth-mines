module
public import TruthMines.Results.LinearQuantumGV.PhaseStage
public import TruthMines.Results.LinearQuantumGV.PhysicalCode

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

attribute [local irreducible] familyCount

abbrev blockSeedLength (n : ℕ) : ℕ := familyCount*n
abbrev totalSeedLength (n : ℕ) : ℕ := ((blockSeedLength n+blockSeedLength n)+blockSeedLength n)+blockSeedLength n

def splitWordEquiv (a b : ℕ) : Word (a+b)≃Word a×Word b where
  toFun x := (x∘leftCol a b,x∘rightCol a b)
  invFun x := Fin.append x.1 x.2
  left_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin a⊕Fin b≃Fin (a+b)).surjective i
    cases j with
    | inl j =>
      change Fin.append (x∘leftCol a b) (x∘rightCol a b) (Fin.castAdd b j)=_
      exact Fin.append_left _ _ _
    | inr j =>
      change Fin.append (x∘leftCol a b) (x∘rightCol a b) (Fin.natAdd a j)=_
      exact Fin.append_right _ _ _
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

def blockSeedEquiv (n : ℕ) : Word (blockSeedLength n)≃PhaseSeed n where
  toFun x r i := x (finProdFinEquiv (r,i))
  invFun x i := x ((finProdFinEquiv : Fin familyCount×Fin n≃Fin (blockSeedLength n)).symm i).1
    ((finProdFinEquiv : Fin familyCount×Fin n≃Fin (blockSeedLength n)).symm i).2
  left_inv x := by
    funext i
    change x ((finProdFinEquiv : Fin familyCount×Fin n≃Fin (blockSeedLength n))
      ((finProdFinEquiv : Fin familyCount×Fin n≃Fin (blockSeedLength n)).symm i))=x i
    exact congrArg x ((finProdFinEquiv : Fin familyCount×Fin n≃Fin (blockSeedLength n)).apply_symm_apply i)
  right_inv x := by funext r i; simp

def splitSeeds (n : ℕ) : Word (totalSeedLength n)≃((PhaseSeed n×PhaseSeed n)×PhaseSeed n)×PhaseSeed n :=
  let b := blockSeedLength n
  (splitWordEquiv (b+b+b) b).trans
    (Equiv.prodCongr ((splitWordEquiv (b+b) b).trans
      (Equiv.prodCongr ((splitWordEquiv b b).trans (Equiv.prodCongr (blockSeedEquiv n) (blockSeedEquiv n)))
        (blockSeedEquiv n))) (blockSeedEquiv n))

def control₁ (n : ℕ) (r : Fin familyCount) (i : Fin n) : Fin (totalSeedLength n) :=
  let b:=blockSeedLength n
  leftCol (b+b+b) b (leftCol (b+b) b (leftCol b b (finProdFinEquiv (r,i))))
def control₂ (n : ℕ) (r : Fin familyCount) (i : Fin n) : Fin (totalSeedLength n) :=
  let b:=blockSeedLength n
  leftCol (b+b+b) b (leftCol (b+b) b (rightCol b b (finProdFinEquiv (r,i))))
def control₃ (n : ℕ) (r : Fin familyCount) (i : Fin n) : Fin (totalSeedLength n) :=
  let b:=blockSeedLength n
  leftCol (b+b+b) b (rightCol (b+b) b (finProdFinEquiv (r,i)))
def control₄ (n : ℕ) (r : Fin familyCount) (i : Fin n) : Fin (totalSeedLength n) :=
  let b:=blockSeedLength n
  rightCol (b+b+b) b (finProdFinEquiv (r,i))

/-- Two independently selected phase stages interleaved with their
Hadamard conjugates, all on precisely n physical qubits. -/
noncomputable def quantumArchitecture {n : ℕ} (F : BalancingFamily n) :
    Architecture n (totalSeedLength n) :=
  phaseStage F (control₁ n) ++
    [siteLayer false (fun _=>none)] ++ phaseStage F (control₂ n) ++ [siteLayer false (fun _=>none)] ++
    phaseStage F (control₃ n) ++
    [siteLayer false (fun _=>none)] ++ phaseStage F (control₄ n) ++ [siteLayer false (fun _=>none)]

theorem quantumArchitecture_label {n : ℕ} (F : BalancingFamily n)
    (seed : Word (totalSeedLength n)) (p : PauliLabel n) :
    runLabel (quantumArchitecture F) seed p=fourShear F.B (splitSeeds n seed) p := by
  have h1 : (splitSeeds n seed).1.1.1=(fun r i=>seed (control₁ n r i)) := rfl
  have h2 : (splitSeeds n seed).1.1.2=(fun r i=>seed (control₂ n r i)) := rfl
  have h3 : (splitSeeds n seed).1.2=(fun r i=>seed (control₃ n r i)) := rfl
  have h4 : (splitSeeds n seed).2=(fun r i=>seed (control₄ n r i)) := rfl
  simp only [quantumArchitecture,runLabel_append,phaseStage_label,hLayer_label,fourShear,threeShear,
    lowerShear,upperShear,h1,h2,h3,h4]

theorem quantumArchitecture_optional {n : ℕ} (F : BalancingFamily n) :
    OnlyOptionalPhase (quantumArchitecture F) := by
  unfold quantumArchitecture
  exact (((((((phaseStage_onlyOptionalPhase F (control₁ n)).append siteLayer_h_fixed).append
    (phaseStage_onlyOptionalPhase F (control₂ n))).append siteLayer_h_fixed).append
    (phaseStage_onlyOptionalPhase F (control₃ n))).append siteLayer_h_fixed).append
    (phaseStage_onlyOptionalPhase F (control₄ n))).append siteLayer_h_fixed

noncomputable def quantumGateBound : ℕ := 4*familyCount*(2*balancingGateConstant+1)+4
noncomputable def quantumDepthBound : ℕ := 4*familyCount*(4*balancingDepthConstant+1)+4

theorem quantumArchitecture_size {n : ℕ} (F : BalancingFamily n) :
    architectureSize (quantumArchitecture F)≤quantumGateBound*n := by
  simp only [quantumArchitecture,architectureSize_append,siteLayer_size]
  have h1 := phaseStage_size F (control₁ n)
  have h2 := phaseStage_size F (control₂ n)
  have h3 := phaseStage_size F (control₃ n)
  have h4 := phaseStage_size F (control₄ n)
  unfold quantumGateBound
  nlinarith

theorem quantumArchitecture_depth {n : ℕ} (F : BalancingFamily n) :
    architectureDepth (quantumArchitecture F)≤quantumDepthBound*(Nat.log 2 n+1) := by
  simp only [quantumArchitecture,architectureDepth_append]
  change architectureDepth (phaseStage F (control₁ n))+1+
    architectureDepth (phaseStage F (control₂ n))+1+
    architectureDepth (phaseStage F (control₃ n))+1+
    architectureDepth (phaseStage F (control₄ n))+1≤_
  have h1 := phaseStage_depth F (control₁ n)
  have h2 := phaseStage_depth F (control₂ n)
  have h3 := phaseStage_depth F (control₃ n)
  have h4 := phaseStage_depth F (control₄ n)
  unfold quantumDepthBound
  nlinarith

theorem quantumArchitecture_point_fraction {n : ℕ} (F : BalancingFamily n)
    (p q : PauliLabel n) (hp : p≠0) :
    fraction (fun seed : Word (totalSeedLength n)=>runLabel (quantumArchitecture F) seed p=q)≤
      2*(1/(2:ℝ)^n)^2 := by
  have he : ∀ seed : Word (totalSeedLength n), runLabel (quantumArchitecture F) seed p=q ↔
      fourShear F.B (splitSeeds n seed) p=q := by intro seed; rw [quantumArchitecture_label]
  rw [fraction_congr he]
  change fraction ((fun a=>fourShear F.B a p=q)∘splitSeeds n)≤_
  rw [fraction_equiv]
  exact fourShear_point_bound F.B F.B_zero F.B_uniform p q hp

theorem quantumArchitecture_fiber_bound {n : ℕ} (F : BalancingFamily n)
    (p q : PauliLabel n) (hp : p≠0) :
    fiberCount (quantumArchitecture F) p q*4^n≤2*2^totalSeedLength n := by
  classical
  have h := quantumArchitecture_point_fraction F p q hp
  rw [fraction_eq_filter,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  change ((fiberCount (quantumArchitecture F) p q:ℕ):ℝ)/((2^totalSeedLength n:ℕ):ℝ)≤_ at h
  push_cast at h
  have h2 : (0:ℝ)<2^(totalSeedLength n) := by positivity
  have h4 : (0:ℝ)<4^n := by positivity
  have hh := (div_le_iff₀ h2).1 h
  have he : (2:ℝ)*(1/2^n)^2*2^totalSeedLength n*4^n=2*2^totalSeedLength n := by
    have hpow : (4:ℝ)^n=((2:ℝ)^n)^2 := by
      calc _ = ((2:ℝ)^2)^n := by norm_num
           _ = _ := by rw [← pow_mul, Nat.mul_comm 2 n,pow_mul]
    rw [hpow]
    field_simp
  have hh' := (mul_le_mul_of_nonneg_right hh h4.le).trans_eq he
  exact_mod_cast hh'

theorem normalizer_card_le {n k : ℕ} (hk : k≤n)
    [DecidablePred (InputNormalizer (n:=n) k)] :
    (univ.filter (InputNormalizer (n:=n) k)).card≤2^(n+k) := by
  classical
  let e : PauliLabel n→Word k×Word n :=
    fun p => (fun i => p.1 (Fin.castLE hk i),p.2)
  have hinj : Set.InjOn e (↑(univ.filter (InputNormalizer (n:=n) k))) := by
    intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Prod.ext
    · funext i
      by_cases hi : i.val<k
      · exact congrFun (congrArg Prod.fst h) ⟨i.val,hi⟩
      · rw [ha' i (by omega),hb' i (by omega)]
    · exact congrArg (fun p : Word k×Word n=>p.2) h
  calc
    _ ≤ (univ : Finset (Word k×Word n)).card := Finset.card_le_card_of_injOn e
      (fun _ _=>Finset.mem_univ _) hinj
    _ = _ := by simp [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_add,Nat.mul_comm]

theorem failure_fraction_bound {n s k : ℕ} (A : Architecture n s) (hk : k≤n)
    (hpoint : ∀ p q : PauliLabel n,p≠0 →
      fraction (fun seed : Word s=>runLabel A seed p=q)≤2*(1/(2:ℝ)^n)^2)
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ<3/4) :
    fraction (fun seed : Word s=>¬PureDistance A seed k δ)≤
      2*Real.exp ((k:ℝ)*Real.log 2-(n:ℝ)*(Real.log 2-Real.binEntropy δ-δ*Real.log 3)) := by
  classical
  let P : Finset (PauliLabel n) := univ.filter (fun p=>p≠0 ∧ InputNormalizer k p)
  let Q : Finset (PauliLabel n) := univ.filter (fun q=>(pauliWeight q:ℝ)≤δ*n)
  have he (seed : Word s) : ¬PureDistance A seed k δ ↔
      ∃ p∈P,∃ q∈Q,runLabel A seed p=q := by
    unfold PureDistance
    push_neg
    constructor
    · rintro ⟨p,hp,hn,hw⟩
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp,hn⟩,runLabel A seed p,
        mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
    · rintro ⟨p,hp,q,hq,he⟩
      have hp' := (mem_filter.mp hp).2
      refine ⟨p,hp'.1,hp'.2,?_⟩
      rw [he]
      exact (mem_filter.mp hq).2
  have hpCard : P.card≤2^(n+k) := by
    refine (Finset.card_le_card (show P⊆univ.filter (InputNormalizer (n:=n) k) from ?_)).trans
      (normalizer_card_le hk)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2⟩
  have hqCard := pauli_ball_bound n δ hδ hδ'
  rw [fraction_congr he]
  calc
    _ ≤ ∑ p∈P, fraction (fun seed : Word s=>∃ q∈Q,runLabel A seed p=q) := fraction_union_le _ _
    _ ≤ ∑ p∈P,∑ q∈Q,fraction (fun seed : Word s=>runLabel A seed p=q) :=
      Finset.sum_le_sum fun p _ => fraction_union_le _ _
    _ ≤ ∑ p∈P,∑ q∈Q,2*(1/(2:ℝ)^n)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q _
      exact hpoint p q (mem_filter.mp hp).2.1
    _ = (P.card:ℝ)*Q.card*(2*(1/(2:ℝ)^n)^2) := by simp; ring
    _ ≤ (2:ℝ)^(n+k)*Real.exp ((n:ℝ)*(Real.binEntropy δ+δ*Real.log 3))*
        (2*(1/(2:ℝ)^n)^2) := by
      gcongr
      exact_mod_cast hpCard
    _ = _ := by
      rw [pow_add]
      have hpow (j : ℕ) : (2:ℝ)^j=Real.exp ((j:ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      rw [hpow n,hpow k]
      rw [one_div,← Real.exp_neg,← Real.exp_nat_mul]
      rw [show ((k:ℝ)*Real.log 2-(n:ℝ)*(Real.log 2-Real.binEntropy δ-δ*Real.log 3))=
        (n:ℝ)*Real.log 2+(k:ℝ)*Real.log 2+(n:ℝ)*(Real.binEntropy δ+δ*Real.log 3)+
          (2:ℝ)*(-(n:ℝ)*Real.log 2) by ring]
      simp only [Real.exp_add]
      ring

theorem failure_count_of_fraction {n s k : ℕ} (A : Architecture n s) (hk : k≤n)
    (hpoint : ∀ p q : PauliLabel n,p≠0 →
      fraction (fun seed : Word s=>runLabel A seed p=q)≤2*(1/(2:ℝ)^n)^2)
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ<3/4) :
    ((failureCount A k δ:ℝ)≤(2:ℝ)^s*2*
      Real.exp ((k:ℝ)*Real.log 2-(n:ℝ)*(Real.log 2-Real.binEntropy δ-δ*Real.log 3))) ∧
    (((k:ℝ)*Real.log 2-(n:ℝ)*(Real.log 2-Real.binEntropy δ-δ*Real.log 3)) < -Real.log 2 →
      ∃ seed : Word s,PureDistance A seed k δ ∧ PhysicalPureDistance A seed k δ) := by
  classical
  have h := failure_fraction_bound A hk hpoint δ hδ hδ'
  constructor
  · rw [fraction_eq_filter,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
    change (failureCount A k δ:ℝ)/((2^s:ℕ):ℝ)≤_ at h
    push_cast at h
    have hh := (div_le_iff₀ (by positivity : 0<(2:ℝ)^s)).1 h
    simpa [mul_assoc,mul_comm,mul_left_comm] using hh
  · intro hb
    have he := Real.exp_lt_exp.mpr hb
    rw [Real.exp_neg,Real.exp_log (by norm_num : 0<(2:ℝ))] at he
    have hbad : fraction (fun seed : Word s=>¬PureDistance A seed k δ)<1 := by linarith
    obtain ⟨seed,hseed⟩ := fraction_exists_of_lt_one hbad
    exact ⟨seed,not_not.mp hseed,physicalPure_of_pure A seed hk δ (not_not.mp hseed)⟩

end TruthMines.Results.LinearQuantumGV
