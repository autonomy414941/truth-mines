module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupBit
public import TruthMines.Core.Complexity.SubexponentialSAT.SignedCoefficientTable
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceFormScan

/-! The finite coefficient tables are indexed by the actual packed
labels and node. Their sizes depend on fixed algorithm parameters
only. Runtime code uses elementary row-major indexing and residue
lookup, not a polynomial or spectral oracle. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open GroupLabel FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary Polynomial

noncomputable def packedLabelEquiv {Q g : ℕ} (hg : 0 < g) :
    ArrayLabel (Fin Q) (Fin g) ≃ Fin ((g*g)^Q) :=
  Equiv.ofBijective (labelPack hg) ⟨labelPack_injective hg,labelPack_surjective hg⟩

noncomputable def addressedPairEquiv (a b : ℕ) (hb : 0 < b) : Fin a×Fin b≃Fin (a*b) :=
  Equiv.ofBijective (fun i => addressedGroup i.1 i.2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Prod.ext (addressedGroup_inj hb h).1 (addressedGroup_inj hb h).2,by simp⟩)

@[simp] theorem packedLabelEquiv_symm_apply {Q g : ℕ} (hg : 0 < g) (i : ArrayLabel (Fin Q) (Fin g)) :
    (packedLabelEquiv hg).symm (labelPack hg i)=i :=
  Equiv.symm_apply_apply (packedLabelEquiv hg) i

theorem addressedPairEquiv_apply {a b : ℕ} (hb : 0 < b) (i : Fin a) (j : Fin b) :
    addressedPairEquiv a b hb (i,j)=addressedGroup i j := rfl

namespace BoundedLanguage.Expression

variable {S A : Type}

def pairAddress (b : ℕ) (x y : Expr S A) : Expr S A :=
  .binary .add (.binary .mul x (.constant b)) y

theorem pairAddress_good {a b : ℕ} (_hb : 0 < b) (x y : Expr S A) (i : Fin a) (j : Fin b)
    (M : Registers S A) (B : ℕ) (hx : x.Good B M) (hy : y.Good B M)
    (hI : x.eval M=i.val) (hJ : y.eval M=j.val) (hAb : a*b≤B) :
    (pairAddress b x y).Good B M ∧
      (pairAddress b x y).eval M=(addressedGroup i j).val := by
  have hA : 0 < a := i.isLt.pos
  have hbB : b≤B := (Nat.le_mul_of_pos_left _ hA).trans hAb
  have hiB : i.val*b≤B := (Nat.mul_le_mul_right _ i.isLt.le).trans hAb
  have hV : (pairAddress b x y).eval M=(addressedGroup i j).val := by
    change x.eval M*b+y.eval M=i.val*b+j.val
    rw [hI,hJ]
  exact ⟨⟨⟨hx,hbB,by change x.eval M*b≤B; rwa [hI]⟩,hy,
    by change (pairAddress b x y).eval M≤B; rw [hV]; exact (addressedGroup i j).isLt.le.trans hAb⟩,hV⟩

theorem eq_good (x y : Expr S A) (M : Registers S A) (B : ℕ) (hx : x.Good B M) (hy : y.Good B M)
    (hB : 1≤B) : (Expr.binary .eq x y).Good B M := by
  refine ⟨hx,hy,?_⟩
  change (if x.eval M=y.eval M then 1 else 0)≤B
  split <;> omega

theorem mul_good (x y : Expr S A) (M : Registers S A) (B a b : ℕ)
    (hx : x.Good B M) (hy : y.Good B M) (hxB : x.eval M≤a) (hyB : y.eval M≤b)
    (hB : a*b≤B) : (Expr.binary .mul x y).Good B M :=
  ⟨hx,hy,(Nat.mul_le_mul hxB hyB).trans hB⟩

end BoundedLanguage.Expression

namespace CoefficientTable

variable {Q g : ℕ}
local notation "D" => ((g*g)^Q)

def index (t : Fin Q) (i j : Fin D) : Fin ((Q*D)*D) :=
  addressedGroup (addressedGroup t i) j

noncomputable def localValue (hg : 0 < g) (R : ℕ) (z : Fin ((Q*D)*D)) : ℤ :=
  let hD : 0 < D := by positivity
  let (u,j) := (addressedPairEquiv (Q*D) D hD).symm z
  let (t,i) := (addressedPairEquiv Q D hD).symm u
  integerLocalCoefficient R ((packedLabelEquiv hg).symm i) ((packedLabelEquiv hg).symm j) t

theorem localValue_index (hg : 0 < g) (R : ℕ) (t : Fin Q) (i j : ArrayLabel (Fin Q) (Fin g)) :
    localValue hg R (index t (labelPack hg i) (labelPack hg j))=integerLocalCoefficient R i j t := by
  unfold localValue index
  rw [← addressedPairEquiv_apply (show 0 < D by positivity)]
  simp only [Equiv.symm_apply_apply]
  rw [← addressedPairEquiv_apply (show 0 < D by positivity)]
  simp only [Equiv.symm_apply_apply,packedLabelEquiv_symm_apply]

def taylorIndex (R : ℕ) (t : Fin Q) (i j : Fin D) (h : Fin (2*R+1)) : Fin (((Q*D)*D)*(2*R+1)) :=
  addressedGroup (index t i j) h

noncomputable def taylorValue (hg : 0 < g) (R : ℕ) (z : Fin (((Q*D)*D)*(2*R+1))) : ℤ :=
  let hD : 0 < D := by positivity
  let (w,h) := (addressedPairEquiv ((Q*D)*D) (2*R+1) (by omega)).symm z
  let (u,j) := (addressedPairEquiv (Q*D) D hD).symm w
  let (t,i) := (addressedPairEquiv Q D hD).symm u
  ((integerDeformation R ((packedLabelEquiv hg).symm i) ((packedLabelEquiv hg).symm j)).taylor
    ((t.val : ℤ)+1)).coeff h.val

theorem taylorValue_index (hg : 0 < g) (R : ℕ) (t : Fin Q) (i j : ArrayLabel (Fin Q) (Fin g))
    (h : Fin (2*R+1)) :
    taylorValue hg R (taylorIndex R t (labelPack hg i) (labelPack hg j) h)=
      ((integerDeformation R i j).taylor ((t.val : ℤ)+1)).coeff h.val := by
  unfold taylorValue taylorIndex index
  rw [← addressedPairEquiv_apply (show 0 < 2*R+1 by omega)]
  simp only [Equiv.symm_apply_apply]
  rw [← addressedPairEquiv_apply (show 0 < D by positivity)]
  simp only [Equiv.symm_apply_apply]
  rw [← addressedPairEquiv_apply (show 0 < D by positivity)]
  simp only [Equiv.symm_apply_apply,packedLabelEquiv_symm_apply]

variable {S A : Type}

def address (count : ℕ) (node target source : Expr S A) : Expr S A :=
  pairAddress count (pairAddress count node target) source

theorem address_good (hg : 0 < g) (node target source : Expr S A) (t : Fin Q) (i j : Fin D)
    (M : Registers S A) (B : ℕ) (hn : node.Good B M) (hi : target.Good B M) (hj : source.Good B M)
    (hnt : node.eval M=t.val) (hit : target.eval M=i.val) (hjt : source.eval M=j.val)
    (hB : (Q*D)*D≤B) :
    (address D node target source).Good B M ∧ (address D node target source).eval M=(index t i j).val := by
  have hD : 0 < D := by positivity
  have hB' : Q*D≤B := (Nat.le_mul_of_pos_right _ hD).trans hB
  obtain ⟨hP,hPv⟩ := pairAddress_good hD node target t i M B hn hi hnt hit hB'
  exact pairAddress_good hD (pairAddress D node target) source (addressedGroup t i) j M B hP hj hPv hjt hB

end CoefficientTable

end TruthMines.Core.Complexity.SubexponentialSAT
