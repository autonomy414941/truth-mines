module
public import TruthMines.Results.LinearQuantumGV.Catalytic

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Borrow a set of input wires, disjoint from the active input part,
as scratch. They are restored even if their input is arbitrary and
entangled; the statement is an exact linear reversible transformation. -/
noncomputable def borrowedReadout {a k m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m)
    (f : Fin a↪Fin k) (g : Fin E.scratch↪Fin k) (h : ∀ i j,f i≠g j) :
    WireCircuit (Fin k⊕Fin m) :=
  WireCircuit.map (disjointSumEmb ((disjointSumEmb f g h).trans (inlEmb _ _))
    (inrEmb _ _) (by intro i j; simp [inlEmb,inrEmb])) (catalyticReadout E R)

theorem borrowedReadout_eval {a k m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m)
    (f : Fin a↪Fin k) (g : Fin E.scratch↪Fin k) (h : ∀ i j,f i≠g j)
    (x : Word k) (y : Word m) :
    (borrowedReadout E R f g h).eval (Sum.elim x y)=
      Sum.elim x (y+R.matrix.mulVec (Fin.append (x∘f) (E.output (x∘f)))) := by
  let e : ((Fin a⊕Fin E.scratch)⊕Fin m)↪(Fin k⊕Fin m) :=
    disjointSumEmb ((disjointSumEmb f g h).trans (inlEmb _ _))
    (inrEmb _ _) (by intro i j; simp [inlEmb,inrEmb])
  have heq : (Sum.elim x y)∘e = Sum.elim (Sum.elim (x∘f) (x∘g)) y := by
    funext i
    rcases i with (i|i)|i <;> rfl
  have he := WireCircuit.eval_map (catalyticReadout E R) e (Sum.elim x y)
  rw [heq,catalyticReadout_eval] at he
  funext i
  cases i with
  | inr i =>
    exact congrFun he (Sum.inr i)
  | inl i =>
    by_cases hf : i∈Set.range f
    · obtain ⟨j,rfl⟩ := hf
      exact congrFun he (Sum.inl (Sum.inl j))
    · by_cases hg : i∈Set.range g
      · obtain ⟨j,rfl⟩ := hg
        exact congrFun he (Sum.inl (Sum.inr j))
      · change (WireCircuit.map e (catalyticReadout E R)).eval _ (.inl i)=_
        apply WireCircuit.eval_map_outside
        rintro ⟨q,hq⟩
        rcases q with (q|q)|q
        · exact hf ⟨q,Sum.inl.inj hq⟩
        · exact hg ⟨q,Sum.inl.inj hq⟩
        · cases hq

theorem borrowedReadout_size {a k m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m)
    (f : Fin a↪Fin k) (g : Fin E.scratch↪Fin k) (h : ∀ i j,f i≠g j) :
    (borrowedReadout E R f g h).size=(catalyticReadout E R).size :=
  WireCircuit.size_map _ _

theorem borrowedReadout_depth {a k m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m)
    (f : Fin a↪Fin k) (g : Fin E.scratch↪Fin k) (h : ∀ i j,f i≠g j) :
    (borrowedReadout E R f g h).depth=(catalyticReadout E R).depth :=
  WireCircuit.depth_map _ _

/-- Two systematic encoders operate on the two halves of the source
register. Each borrows scratch only from the other half. -/
structure SourceSplit (k : ℕ) where
  a : ℕ
  b : ℕ
  left : Fin a↪Fin k
  right : Fin b↪Fin k
  nonoverlap : ∀ i j,left i≠right j
  covers : ∀ i : Fin k, i∈Set.range left ∨ i∈Set.range right
  sum : a+b=k
  a_small : a≤b
  b_small : b≤a+1

def halfSplit (k : ℕ) : SourceSplit k := by
  let a := k/2
  let b := k-a
  have h : a+b=k := by dsimp [a,b]; omega
  let e : Fin (a+b)≃Fin k := finCongr h
  refine ⟨a,b,(leftCol a b).trans e.toEmbedding,(rightCol a b).trans e.toEmbedding,?_,?_,h,?_,?_⟩
  · intro i j hij
    have hh := congrArg Fin.val (e.injective hij)
    simp [leftCol_apply,rightCol_apply] at hh
    omega
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := (finSumFinEquiv : Fin a⊕Fin b≃Fin (a+b)).surjective j
    cases v with
    | inl v => exact Or.inl ⟨v,rfl⟩
    | inr v => exact Or.inr ⟨v,rfl⟩
  · dsimp [a,b]; omega
  · dsimp [a,b]; omega

noncomputable def SourceSplit.encoded {k : ℕ} (D : SourceSplit k) (x : Word k) :
    Word ((D.a+D.a)+(D.b+D.b)) :=
  Fin.append (Fin.append (x∘D.left) ((goodEncoder D.a).output (x∘D.left)))
    (Fin.append (x∘D.right) ((goodEncoder D.b).output (x∘D.right)))

theorem SourceSplit.encoded_weight {k : ℕ} (D : SourceSplit k) (hk : 2≤k)
    (x : Word k) (hx : x≠0) :
    expansionRate*((D.a+D.a)+(D.b+D.b):ℕ)≤(hammingNorm (D.encoded x):ℝ) := by
  have ha : k≤3*D.a := by have h := D.a_small; have h' := D.b_small; have hs := D.sum; omega
  have hb : k≤3*D.b := by have h := D.a_small; have hs := D.sum; omega
  have hne : x∘D.left≠0 ∨ x∘D.right≠0 := by
    by_contra! h
    apply hx
    funext i
    rcases D.covers i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact congrFun h.1 j
    · exact congrFun h.2 j
  unfold SourceSplit.encoded
  rw [hammingNorm_append]
  push_cast
  have hs : (D.a:ℝ)+D.b=k := by exact_mod_cast D.sum
  have ha' : (k:ℝ)≤3*D.a := by exact_mod_cast ha
  have hb' : (k:ℝ)≤3*D.b := by exact_mod_cast hb
  rcases hne with h|h
  · have he := goodEncoder_good D.a _ h
    have hn : 0≤(hammingNorm (Fin.append (x∘D.right) ((goodEncoder D.b).output (x∘D.right))):ℝ) := by positivity
    unfold expansionRate encoderRate at *
    linarith
  · have he := goodEncoder_good D.b _ h
    have hn : 0≤(hammingNorm (Fin.append (x∘D.left) ((goodEncoder D.a).output (x∘D.left))):ℝ) := by positivity
    unfold expansionRate encoderRate at *
    linarith

noncomputable def SourceSplit.leftScratch {k : ℕ} (D : SourceSplit k) :
    Fin (goodEncoder D.a).scratch↪Fin k :=
  (Fin.castLEEmb (by
    have h := (goodEncoder D.a).scratch_bound
    have h' := D.a_small
    omega)).trans D.right

noncomputable def SourceSplit.rightScratch {k : ℕ} (D : SourceSplit k) :
    Fin (goodEncoder D.b).scratch↪Fin k :=
  (Fin.castLEEmb (by
    have h := (goodEncoder D.b).scratch_bound
    have h' := D.b_small
    omega)).trans D.left

theorem SourceSplit.leftScratch_disjoint {k : ℕ} (D : SourceSplit k) :
    ∀ i j,D.left i≠D.leftScratch j :=
  fun i j => D.nonoverlap i _

theorem SourceSplit.rightScratch_disjoint {k : ℕ} (D : SourceSplit k) :
    ∀ i j,D.right i≠D.rightScratch j :=
  fun i j => (D.nonoverlap _ i).symm

noncomputable def SourceSplit.readout {k m : ℕ} (D : SourceSplit k)
    (_hk : 2≤k) (R : SparseMap ((D.a+D.a)+(D.b+D.b)) m) :
    WireCircuit (Fin k⊕Fin m) :=
  borrowedReadout (goodEncoder D.a) (R.selectCols (leftCol (D.a+D.a) (D.b+D.b)))
    D.left D.leftScratch D.leftScratch_disjoint ++
  borrowedReadout (goodEncoder D.b) (R.selectCols (rightCol (D.a+D.a) (D.b+D.b)))
    D.right D.rightScratch D.rightScratch_disjoint

theorem SourceSplit.readout_eval {k m : ℕ} (D : SourceSplit k) (hk : 2≤k)
    (R : SparseMap ((D.a+D.a)+(D.b+D.b)) m) (x : Word k) (y : Word m) :
    (D.readout hk R).eval (Sum.elim x y)=Sum.elim x (y+R.matrix.mulVec (D.encoded x)) := by
  rw [SourceSplit.readout,WireCircuit.eval_append,borrowedReadout_eval,borrowedReadout_eval]
  unfold SourceSplit.encoded
  rw [R.split_mulVec]
  congr 1
  abel

theorem SourceSplit.readout_size {k m : ℕ} (D : SourceSplit k) (hk : 2≤k)
    (R : SparseMap ((D.a+D.a)+(D.b+D.b)) m) :
    (D.readout hk R).size≤(4*encoderConstant+33*expansionSamples*2*R.depth+R.depth)*k := by
  rw [SourceSplit.readout,WireCircuit.size_append,borrowedReadout_size,borrowedReadout_size]
  have h1 := catalyticReadout_size (goodEncoder D.a) (R.selectCols (leftCol (D.a+D.a) (D.b+D.b)))
  have h2 := catalyticReadout_size (goodEncoder D.b) (R.selectCols (rightCol (D.a+D.a) (D.b+D.b)))
  rw [SparseMap.selectCols_depth] at h1 h2
  have hs := D.sum
  calc _ ≤ _ := Nat.add_le_add h1 h2
       _ = _ := by rw [← Nat.mul_add,hs]

theorem SourceSplit.readout_depth {k m : ℕ} (D : SourceSplit k) (hk : 2≤k)
    (R : SparseMap ((D.a+D.a)+(D.b+D.b)) m) :
    (D.readout hk R).depth≤8*encoderConstant*(Nat.log 2 k)+2*R.depth*(1+66*expansionSamples) := by
  rw [SourceSplit.readout,WireCircuit.depth_append,borrowedReadout_depth,borrowedReadout_depth]
  have h1 := catalyticReadout_depth (goodEncoder D.a) (R.selectCols (leftCol (D.a+D.a) (D.b+D.b)))
  have h2 := catalyticReadout_depth (goodEncoder D.b) (R.selectCols (rightCol (D.a+D.a) (D.b+D.b)))
  rw [SparseMap.selectCols_depth] at h1 h2
  have ha : (goodEncoder D.a).levels≤Nat.log 2 k := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    have hh := (goodEncoder D.a).levels_bound
    have hs := D.sum
    exact hh.trans (by omega)
  have hb : (goodEncoder D.b).levels≤Nat.log 2 k := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    have hh := (goodEncoder D.b).levels_bound
    have hs := D.sum
    exact hh.trans (by omega)
  nlinarith

end TruthMines.Results.LinearQuantumGV
