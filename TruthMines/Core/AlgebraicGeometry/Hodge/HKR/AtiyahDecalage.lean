module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.JetGradedNaturality

/-! # Comparing two different iterations of the Atiyah class

Tensoring the original extension repeatedly gives the usual ordered
powers of the coefficient's Atiyah class. Taking the jet instead of
each successive cotangent tensor gives different individual classes.
Their composites agree with the décalage sign, by graded naturality. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Parentheses of the ordinary powers are fixed once: the newest
cotangent factor is always on the left of the coefficient. -/
def jetCoefficientObject : ℕ → PresheafOfModulesOfCommRing.{u} (siteRings X)
  | 0 => M
  | n+1 => (cotangentTensorFunctor f).obj (jetCoefficientObject n)

def repeatedJetMiddle : ℕ → PresheafOfModulesOfCommRing.{u} (siteRings X)
  | 0 => (standardJets f M).X₂
  | n+1 => (cotangentTensorFunctor f).obj (repeatedJetMiddle n)

def repeatedJetIncl : (n : ℕ) → jetCoefficientObject f M (n+1) ⟶ repeatedJetMiddle f M n
  | 0 => (standardJets f M).f
  | n+1 => (cotangentTensorFunctor f).map (repeatedJetIncl n)

def repeatedJetRed : (n : ℕ) → repeatedJetMiddle f M n ⟶ jetCoefficientObject f M n
  | 0 => (standardJets f M).g
  | n+1 => (cotangentTensorFunctor f).map (repeatedJetRed n)

theorem repeatedJet_zero (n : ℕ) : repeatedJetIncl f M n ≫ repeatedJetRed f M n = 0 := by
  induction n with
  | zero => exact (standardJets f M).zero
  | succ n ih =>
    change (cotangentTensorFunctor f).map (repeatedJetIncl f M n) ≫
      (cotangentTensorFunctor f).map (repeatedJetRed f M n) = _
    rw [← Functor.map_comp, ih, Functor.map_zero]

/-- `Ω^⊗n ⊗ J¹(M)`, not `J¹(Ω^⊗n ⊗ M)`. -/
def repeatedJet (n : ℕ) := ShortComplex.mk (repeatedJetIncl f M n) (repeatedJetRed f M n) (repeatedJet_zero f M n)

variable [IsAffine S] [Smooth f]

theorem repeatedJet_shortExact : (n : ℕ) → (repeatedJet f M n).ShortExact
  | 0 => standardJets_shortExact f M
  | n+1 => by
    change ((repeatedJet f M n).map (cotangentTensorFunctor f)).ShortExact
    exact smoothCotangentTensor_shortExact f (repeatedJet_shortExact n)

/-- Compose the original Atiyah class with its successive cotangent
tensor translates. No class of a new jet of a tensor is used here. -/
def tensorAtiyahPower : (n : ℕ) → Ext.{u} M (jetCoefficientObject f M n) n
  | 0 => Ext.mk₀ (𝟙 M)
  | n+1 => (tensorAtiyahPower n).comp (repeatedJet_shortExact f M n).extClass rfl

/-- In contrast, at every step, take the *new* jet of the entire current
tensor coefficient, then use its associated boundary. -/
def coefficientJetTower : (n : ℕ) → Ext.{u} M (jetCoefficientObject f M n) n
  | 0 => Ext.mk₀ (𝟙 M)
  | n+1 => (coefficientJetTower n).comp (standardJets_shortExact f (jetCoefficientObject f M n)).extClass rfl

/-- Moving the new Atiyah boundary past a word of n one-extensions
introduces a factor of (-1)^n. -/
theorem slideAtiyah (n : ℕ) :
    (tensorAtiyahPower f M n).comp (standardJets_shortExact f (jetCoefficientObject f M n)).extClass rfl =
      ((-1 : ℤ)^n) • tensorAtiyahPower f M (n+1) := by
  induction n with
  | zero => simp only [pow_zero, one_zsmul]; rfl
  | succ n ih =>
    let a := tensorAtiyahPower f M n
    let b := (repeatedJet_shortExact f M n).extClass
    let c := (standardJets_shortExact f (jetCoefficientObject f M (n+1))).extClass
    let p := (standardJets_shortExact f (jetCoefficientObject f M n)).extClass
    let q := (repeatedJet_shortExact f M (n+1)).extClass
    have cross : b.comp c rfl = -(p.comp q rfl) := by
      have h := atiyahBoundary_interchange f (repeatedJet f M n) (repeatedJet_shortExact f M n)
        (repeatedJet_shortExact f M (n+1))
      calc b.comp c rfl = -(-(b.comp c rfl)) := (neg_neg _).symm
           _ = -(p.comp q rfl) := congrArg Neg.neg h.symm
    change (a.comp b rfl).comp c rfl = _ • (tensorAtiyahPower f M (n+1)).comp q rfl
    rw [Ext.comp_assoc a b c rfl rfl rfl, cross, Ext.comp_neg, ← Ext.comp_assoc a p q rfl rfl rfl]
    change a.comp p rfl = _ at ih
    rw [ih]
    have hlin := (q.postcomp M (rfl : n+1+1=n+1+1)).map_zsmul ((-1 : ℤ)^n) (tensorAtiyahPower f M (n+1))
    change -((q.postcomp M rfl) (((-1 : ℤ)^n) • tensorAtiyahPower f M (n+1))) = _
    rw [hlin, pow_succ, mul_neg_one, neg_zsmul]
    rfl

/-- The native décalage is `(-1)^(n choose 2)`. It comes from genuine
anticommutativity of the two boundary maps, rather than assigning a
correcting sign to the definition of either power. -/
theorem coefficientJetTower_eq_decalage (n : ℕ) :
    coefficientJetTower f M n = ((-1 : ℤ) ^ n.choose 2) • tensorAtiyahPower f M n := by
  induction n with
  | zero => simp [coefficientJetTower, tensorAtiyahPower]
  | succ n ih =>
    let p := (standardJets_shortExact f (jetCoefficientObject f M n)).extClass
    change (coefficientJetTower f M n).comp p rfl = _
    rw [ih]
    change (p.postcomp M rfl) (_ • tensorAtiyahPower f M n) = _
    rw [map_zsmul]
    change _ • ((tensorAtiyahPower f M n).comp p rfl) = _
    rw [slideAtiyah, smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
