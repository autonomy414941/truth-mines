module
public import TruthMines.Results.LinearQuantumGV.Borrowed
public import TruthMines.Results.LinearQuantumGV.PauliMixing

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- A distribution on actual reversible sparse readout circuits. -/
structure ReadoutModel (k m : ℕ) where
  D : SourceSplit k
  hk : 2≤k
  S : SamplingShape ((D.a+D.a)+(D.b+D.b)) m

noncomputable def ReadoutModel.balanced (k m : ℕ) (hk : 2≤k) : ReadoutModel k m := by
  let D := halfSplit k
  have hd : 0<(D.a+D.a)+(D.b+D.b) := by have h := D.sum; omega
  exact ⟨D,hk,balancedShape _ _ hd⟩

abbrev ReadoutModel.Seed {k m : ℕ} (M : ReadoutModel k m) :=
  SamplePerms M.S expansionSamples × SampleCoeffs expansionSamples m

noncomputable def ReadoutModel.sparse {k m : ℕ} (M : ReadoutModel k m) (p : M.Seed) :
    SparseMap ((M.D.a+M.D.a)+(M.D.b+M.D.b)) m :=
  randomSparse M.S p.1 p.2

noncomputable def ReadoutModel.action {k m : ℕ} (M : ReadoutModel k m) (p : M.Seed)
    (x : Word k) : Word m := (M.sparse p).matrix.mulVec (M.D.encoded x)

noncomputable def ReadoutModel.circuit {k m : ℕ} (M : ReadoutModel k m) (p : M.Seed) :
    WireCircuit (Fin k⊕Fin m) := M.D.readout M.hk (M.sparse p)

theorem ReadoutModel.circuit_eval {k m : ℕ} (M : ReadoutModel k m) (p : M.Seed)
    (x : Word k) (y : Word m) :
    (M.circuit p).eval (Sum.elim x y)=Sum.elim x (y+M.action p x) :=
  M.D.readout_eval _ _ _ _

theorem ReadoutModel.action_zero {k m : ℕ} (M : ReadoutModel k m) (p : M.Seed) :
    M.action p 0=0 := by
  have h := M.circuit_eval p 0 0
  have hz : (Sum.elim (0:Word k) (0:Word m))=0 := by
    funext i
    cases i <;> rfl
  have hzero (C : WireCircuit (Fin k⊕Fin m)) : C.eval 0=0 := by
    rw [WireCircuit.eval]
    induction C.ops with
    | nil => rfl
    | cons g G ih =>
      change evalAdds G (g.apply 0)=0
      rw [g.apply_zero,ih]
  rw [hz,hzero] at h
  funext i
  have he := congrFun h (.inr i)
  simpa using he.symm

theorem ReadoutModel.balance_failure {k m : ℕ} (M : ReadoutModel k m) (hm : 240≤m)
    (x : Word k) (hx : x≠0) (v : Word m) :
    fraction (fun p : M.Seed => ¬StrictBalanced (v+M.action p x)) ≤
      2*(1/2:ℝ)^((m:ℝ)/120) := by
  have hd : 0<(M.D.a+M.D.a)+(M.D.b+M.D.b) := by have h := M.D.sum; have h' := M.hk; omega
  exact sparse_balance_failure M.S hd hm (M.D.encoded x) (M.D.encoded_weight M.hk x hx) v

noncomputable def balancingGateConstant : ℕ :=
  4*encoderConstant+33*expansionSamples*2*(2*expansionSamples)+2*expansionSamples

noncomputable def balancingDepthConstant : ℕ :=
  8*encoderConstant+4*expansionSamples*(1+66*expansionSamples)

theorem ReadoutModel.sparse_depth {k m : ℕ} (M : ReadoutModel k m) (hm : m≤2*k)
    (p : M.Seed) : (M.sparse p).depth=2*expansionSamples := by
  unfold ReadoutModel.sparse
  rw [randomSparse_depth,M.S.N_eq]
  have h : (M.D.a+M.D.a)+(M.D.b+M.D.b)=2*k := by have h := M.D.sum; omega
  have hk := M.hk
  rw [h,max_eq_left hm,Nat.div_self (by omega : 0<2*k)]
  omega

theorem ReadoutModel.circuit_size {k m : ℕ} (M : ReadoutModel k m) (hm : m≤2*k)
    (p : M.Seed) : (M.circuit p).size≤balancingGateConstant*k := by
  have h := M.D.readout_size M.hk (M.sparse p)
  rw [M.sparse_depth hm] at h
  exact h

theorem ReadoutModel.circuit_depth {k m : ℕ} (M : ReadoutModel k m) (hm : m≤2*k)
    (p : M.Seed) : (M.circuit p).depth≤balancingDepthConstant*(Nat.log 2 k+1) := by
  have h := M.D.readout_depth M.hk (M.sparse p)
  rw [M.sparse_depth hm] at h
  unfold balancingDepthConstant
  change (M.D.readout M.hk (M.sparse p)).depth≤_
  refine h.trans ?_
  calc
    _ = 8*encoderConstant*Nat.log 2 k+4*expansionSamples*(1+66*expansionSamples) := by ring
    _ ≤ 8*encoderConstant*(Nat.log 2 k+1)+4*expansionSamples*(1+66*expansionSamples)*(Nat.log 2 k+1) := by
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (by omega)
      · simpa using Nat.mul_le_mul_left (4*expansionSamples*(1+66*expansionSamples)) (show 1≤Nat.log 2 k+1 by omega)
    _ = _ := by ring

theorem StrictBalanced.ne_zero {m : ℕ} {x : Word m} (hm : 0<m)
    (h : StrictBalanced x) : x≠0 := by
  intro hz
  rw [hz] at h
  have hh := h.1
  simp [hammingNorm] at hh
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  linarith

/-- Fixed layout for two alternating linear balancing shears. -/
structure BalancingModel (k l : ℕ) where
  M : ReadoutModel k l
  N : ReadoutModel l k
  hk : 2000≤k
  hkl : k≤l
  hlk : l≤k+1

noncomputable def BalancingModel.make (k l : ℕ) (hk : 2000≤k) (hkl : k≤l) (hlk : l≤k+1) :
    BalancingModel k l :=
  ⟨ReadoutModel.balanced k l (by omega),ReadoutModel.balanced l k (by omega),hk,hkl,hlk⟩

abbrev BalancingModel.Seed {k l : ℕ} (A : BalancingModel k l) := A.M.Seed×A.N.Seed

noncomputable def BalancingModel.circuit {k l : ℕ} (A : BalancingModel k l)
    (p : A.Seed) : WireCircuit (Fin (k+l)) :=
  WireCircuit.map finSumFinEquiv.toEmbedding
    (A.M.circuit p.1 ++ WireCircuit.map (Equiv.sumComm (Fin l) (Fin k)).toEmbedding (A.N.circuit p.2))

/-- Retain just the first half of the output in the two-shear circuit. -/
noncomputable def BalancingModel.firstHalf {k l : ℕ} (A : BalancingModel k l)
    (p : A.Seed) (x : Word (k+l)) : Word k := (A.circuit p).eval x ∘ leftCol k l

theorem BalancingModel.firstHalf_eval {k l : ℕ} (A : BalancingModel k l)
    (p : A.Seed) (x : Word (k+l)) :
    A.firstHalf p x = (x∘leftCol k l)+A.N.action p.2 ((x∘rightCol k l)+A.M.action p.1 (x∘leftCol k l)) := by
  let u := x∘leftCol k l
  let v := x∘rightCol k l
  have hx : x∘(finSumFinEquiv : Fin k⊕Fin l≃Fin (k+l)).toEmbedding=Sum.elim u v := by
    funext i; cases i <;> rfl
  have h := WireCircuit.eval_map
    (A.M.circuit p.1 ++ WireCircuit.map (Equiv.sumComm (Fin l) (Fin k)).toEmbedding (A.N.circuit p.2))
    finSumFinEquiv.toEmbedding x
  rw [hx,WireCircuit.eval_append,A.M.circuit_eval] at h
  let y := v+A.M.action p.1 u
  change (A.circuit p).eval x ∘ finSumFinEquiv.toEmbedding =
    (WireCircuit.map (Equiv.sumComm (Fin l) (Fin k)).toEmbedding (A.N.circuit p.2)).eval (Sum.elim u y) at h
  have h2 := WireCircuit.eval_map (A.N.circuit p.2) (Equiv.sumComm (Fin l) (Fin k)).toEmbedding (Sum.elim u y)
  have he : (Sum.elim u y) ∘ (Equiv.sumComm (Fin l) (Fin k)).toEmbedding = Sum.elim y u := by
    funext i
    cases i <;> rfl
  rw [he] at h2
  rw [A.N.circuit_eval] at h2
  funext i
  exact (congrFun h (.inl i)).trans (congrFun h2 (.inr i))

theorem BalancingModel.firstHalf_failure {k l : ℕ} (A : BalancingModel k l)
    (x : Word (k+l)) (hx : x≠0) :
    fraction (fun p : A.Seed => ¬StrictBalanced (A.firstHalf p x)) ≤
      4*(1/2:ℝ)^((k:ℝ)/120) := by
  classical
  let u := x∘leftCol k l
  let v := x∘rightCol k l
  let Y (p : A.M.Seed) := v+A.M.action p u
  let E (p : A.Seed) : Prop := ¬StrictBalanced (u+A.N.action p.2 (Y p.1))
  have hE : ∀ p : A.Seed, (¬StrictBalanced (A.firstHalf p x)) ↔ E p := by
    intro p
    rw [A.firstHalf_eval]
  rw [fraction_congr hE]
  have hk := A.hk
  have hkl := A.hkl
  have hcond (p : A.M.Seed) (hp : Y p≠0) :
      fraction (fun q : A.N.Seed => E (p,q))≤2*(1/2:ℝ)^((k:ℝ)/120) :=
    A.N.balance_failure (by omega) (Y p) hp u
  have hbad : fraction (fun p : A.M.Seed => Y p=0)≤2*(1/2:ℝ)^((k:ℝ)/120) := by
    by_cases hu : u=0
    · have hv : v≠0 := by
        intro hv
        apply hx
        funext i
        obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin k⊕Fin l≃Fin (k+l)).surjective i
        cases j with
        | inl j => exact congrFun hu j
        | inr j => exact congrFun hv j
      rw [fraction_false (fun p : A.M.Seed => by simp [Y,hu,A.M.action_zero,hv])]
      positivity
    · calc
        _ ≤ fraction (fun p : A.M.Seed => ¬StrictBalanced (Y p)) :=
          fraction_mono (fun p hp hb => StrictBalanced.ne_zero (by omega : 0<l) hb hp)
        _ ≤ 2*(1/2:ℝ)^((l:ℝ)/120) := A.M.balance_failure (by omega) u hu v
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          have hh : (k:ℝ)≤l := by exact_mod_cast hkl
          linarith
  calc
    _ ≤ fraction (fun p : A.M.Seed => Y p=0)+2*(1/2:ℝ)^((k:ℝ)/120) :=
      fraction_good_bad (fun p : A.M.Seed=>Y p=0) E _ (by positivity) hcond
    _ ≤ _ := by linarith

theorem BalancingModel.circuit_size {k l : ℕ} (A : BalancingModel k l)
    (p : A.Seed) : (A.circuit p).size≤balancingGateConstant*(k+l) := by
  rw [BalancingModel.circuit,WireCircuit.size_map,WireCircuit.size_append,WireCircuit.size_map,
    Nat.mul_add]
  have hk := A.hk; have hkl := A.hkl; have hlk := A.hlk
  exact Nat.add_le_add (A.M.circuit_size (by omega) _) (A.N.circuit_size (by omega) _)

theorem BalancingModel.circuit_depth {k l : ℕ} (A : BalancingModel k l)
    (p : A.Seed) : (A.circuit p).depth≤2*balancingDepthConstant*(Nat.log 2 (k+l)+1) := by
  rw [BalancingModel.circuit,WireCircuit.depth_map,WireCircuit.depth_append,WireCircuit.depth_map]
  have hk := A.hk; have hkl := A.hkl; have hlk := A.hlk
  have h1 := A.M.circuit_depth (by omega) p.1
  have h2 := A.N.circuit_depth (by omega) p.2
  have h3 : Nat.log 2 k≤Nat.log 2 (k+l) := Nat.log_mono_right (by omega)
  have h4 : Nat.log 2 l≤Nat.log 2 (k+l) := Nat.log_mono_right (by omega)
  nlinarith

end TruthMines.Results.LinearQuantumGV
