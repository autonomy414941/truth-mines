module

public import TruthMines.Core.RingTheory.LocalHomological.BaseLength
public import TruthMines.Core.RingTheory.LocalHomological.ResidueComparison
public import TruthMines.Core.RingTheory.LocalHomological.ProfileRecurrence

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open ComplexTensor

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace LengthTheory

theorem tensorUnit_value (F : LengthTheory R) (K : FiniteComplex R) (i : ℤ) :
    F.value i (finiteTensor K (unitCpx R)) = F.value i K :=
  F.iso i _ _ (HomologicalComplex.rightUnitor K.obj)

end LengthTheory

variable (X : FiniteMod R) {r : ℝ}
variable (hb : ∀ n, 0 < (X.rank n : ℝ)) (hr : 0 < r)
variable (hu : SubexpUpper (normalized (bettiSeq X) r))
variable (A : RateMean (envelope (bettiSeq X) r) r)

/-- Iterate one and the same positive mean on the actual tensor
homology length. All length properties remain available at every stage. -/
def iterTheory (F : LengthTheory R) : ℕ → LengthTheory R
  | 0 => F
  | a+1 => averagedTheory X hb hr hu A (iterTheory F a)

def vanishes (F : LengthTheory R) (e : ℕ) : Prop :=
  ∀ i : ℤ, (e:ℤ) < i → F.value i (unitCpx R)=0

def syzProfile (F : LengthTheory R) (e : ℕ) : ℕ → ℝ :=
  fun n => F.value ((e:ℤ)+1) (syzygyComplex X n)

theorem unitProfile_eq (F : LengthTheory R) (i : ℤ) :
    averagingProfile X F i (unitCpx R) = fun n => F.value i (syzygyComplex X n) := by
  funext n
  exact F.tensorUnit_value _ _

include hb hr hu A in
theorem syzProfile_controlled (F : LengthTheory R) (e : ℕ) :
    Controlled (envelope (bettiSeq X) r) (syzProfile X F e) := by
  change Controlled (envelope (bettiSeq X) r) (fun n => F.value ((e:ℤ)+1) (syzygyComplex X n))
  rw [← unitProfile_eq X F]
  exact averagingProfile_controlled X hb hr hu A F ((e:ℤ)+1) (unitCpx R)

theorem average_unit (F : LengthTheory R) (i : ℤ) :
    averageValue X A F i (unitCpx R) =
      bettiMean A (fun n => F.value i (syzygyComplex X n)) := by
  rw [averageValue,unitProfile_eq]

/-- Above the vanishing range, successive syzygies shift the index
exactly. The equality uses both inequalities from the actual cover cone. -/
theorem dimension_shift (F : LengthTheory R) (e : ℕ) (V : vanishes F e)
    (n : ℕ) (i : ℤ) (hi : (e:ℤ) < i) :
    F.value (i+1) (syzygyComplex X n) = F.value i (syzygyComplex X (n+1)) := by
  have h := F.coverBounds (X.syzygy n) (unitCpx R) (i+1)
  simp only [LengthTheory.tensorUnit_value, show i+1-1=i by omega,
    V (i+1) (by omega), V i hi, mul_zero, zero_add, add_zero] at h
  exact le_antisymm h.1 h.2

theorem dimension_shift_k (F : LengthTheory R) (e : ℕ) (V : vanishes F e)
    (n k : ℕ) :
    F.value ((e:ℤ)+1+k) (syzygyComplex X n)=syzProfile X F e (n+k) := by
  induction k generalizing n with
  | zero => simp [syzProfile]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, dimension_shift X F e V n ((e:ℤ)+1+k) (by omega),
      ih, show n+1+k=n+(k+1) by omega]

include hb hr hu in
/-- One more average preserves high-degree vanishing when the controlled
error profile is annihilated by the mean. -/
theorem preserve_vanishing (F : LengthTheory R) (e q : ℕ)
    (killer : ∀ f : ℕ → ℝ, Controlled (envelope (bettiSeq X) r) f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C*(((n+1:ℕ):ℝ)^q*r^n)) →
      bettiMean A f=0)
    (V : vanishes F e) (P : PolynomialProfile r q (syzProfile X F e)) :
    vanishes (averagedTheory X hb hr hu A F) e := by
  intro i hi
  let k := (i-e-1).toNat
  have hk : i=(e:ℤ)+1+k := by dsimp [k]; omega
  change averageValue X A F i (unitCpx R)=0
  rw [average_unit, hk]
  have he : (fun n => F.value ((e:ℤ)+1+k) (syzygyComplex X n)) =
      fun n => syzProfile X F e (n+k) := by
    funext n
    exact dimension_shift_k X F e V n k
  rw [he,(bettiMean_translate hb hr hu A (syzProfile_controlled X hb hr hu A F e) k).2]
  rw [killer _ (syzProfile_controlled X hb hr hu A F e) ?_,mul_zero]
  obtain ⟨C,hC,hP⟩ := P
  exact ⟨C,hC,fun n => by
    have hn : 0 ≤ syzProfile X F e n := F.nonneg _ _
    rw [abs_of_nonneg hn]
    exact hP n⟩

include hb hr hu in
/-- The one-sided recurrence comes from taking the cover sequence in
the averaged index, not from interchanging two infinite averages. -/
theorem profile_recurrence (F : LengthTheory R) (e : ℕ)
    (V : vanishes F e) (V' : vanishes (averagedTheory X hb hr hu A F) e) (n : ℕ) :
    syzProfile X (averagedTheory X hb hr hu A F) e (n+1) ≤ r*syzProfile X (averagedTheory X hb hr hu A F) e n+syzProfile X F e (n+1) := by
  let W := syzygyComplex X n
  let h := syzProfile X F e (n+1)
  let f := averagingProfile X F ((e:ℤ)+1) W
  let g := averagingProfile X F ((e:ℤ)+1+1) W
  have hg : Controlled (envelope (bettiSeq X) r) g :=
    averagingProfile_controlled X hb hr hu A F _ _
  have hf : Controlled (envelope (bettiSeq X) r) f :=
    averagingProfile_controlled X hb hr hu A F _ _
  have hshift := bettiMean_translate hb hr hu A hf 1
  have hb' := (bettiMean_beta_translate hb hr hu A 0).1
  simp only [Nat.add_zero] at hb'
  have hsum := (hb'.smul h).add hshift.1
  have hpoint : ∀ j, g j ≤ (h • bettiSeq X + fun j => f (j+1)) j := by
    intro j
    have H := (F.coverBounds (X.syzygy j) W ((e:ℤ)+1+1)).1
    rw [show (e:ℤ)+1+1-1=(e:ℤ)+1 by omega] at H
    have hh : F.value ((e:ℤ)+1+1) W = h :=
      dimension_shift X F e V n ((e:ℤ)+1) (by omega)
    change g j ≤ h*(bettiSeq X j)+f (j+1)
    rw [hh] at H
    simpa only [g,f,averagingProfile,bettiSeq,syzygyComplex,mul_comm h] using H
  have hm := bettiMean_mono A hg hsum hpoint
  rw [bettiMean_add A (hb'.smul h) hshift.1,
    bettiMean_smul A hb',bettiMean_self hb hr hu A,mul_one,hshift.2,pow_one] at hm
  change (averagedTheory X hb hr hu A F).value ((e:ℤ)+1) (syzygyComplex X (n+1)) ≤ _
  rw [← dimension_shift X (averagedTheory X hb hr hu A F) e V' n ((e:ℤ)+1) (by omega)]
  exact hm.trans (le_of_eq (add_comm _ _))

private theorem sum_div_real {I : Type} (s : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ j∈s, f j)/a = ∑ j∈s, f j/a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem normalizedConvolution {r : ℝ} (hr : 0 < r) (h : ℕ → ℝ) (i : ℕ) :
    (∑ j∈range (i+1), r^j*h (i-j))/r^i =
      ∑ j∈range (i+1), h j/r^j := by
  rw [sum_div_real]
  calc
    _ = ∑ j∈range (i+1), h (i-j)/r^(i-j) := by
      apply sum_congr rfl
      intro j hj
      have hle : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [show r^i=r^j*r^(i-j) by rw [←pow_add,Nat.add_sub_of_le hle]]
      field_simp [pow_ne_zero _ hr.ne']
    _ = _ := by simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun j => h j/r^j) (i+1))

namespace MaximalGenerators

variable (G : MaximalGenerators R)

abbrev residueModule (R : Type u) [CommRing R] [IsLocalRing R] : FiniteMod R :=
  FiniteMod.mk (ModuleCat.of R (ResidueField R)) inferInstance

end MaximalGenerators

namespace LengthTheory

/-- If the unit vanishes at degree `e+1`, the actual residue
resolution leaves only the positive free terms. -/
theorem residue_successor_bound (F : LengthTheory R) (e : ℕ)
    (hvanish : F.value ((e:ℤ)+1) (unitCpx R)=0) :
    F.value (e+1:ℕ) (residueCpx R) ≤
      ∑ j∈range (e+1), ((MaximalGenerators.residueModule R).rank (j+1):ℝ)*F.value ((e-j:ℕ):ℤ) (unitCpx R) := by
  let k := MaximalGenerators.residueModule R
  have h := F.tensorBound k.freeCpx (unitCpx R) (e+1)
  rw [LengthTheory.tensorUnit_value,F.quasiIso _ _ k.pointCpx k.augmentation] at h
  rw [sum_range_succ',Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,
    hvanish,mul_zero,add_zero] at h
  apply h.trans
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ e := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [show (e:ℤ)+1-((j+1:ℕ):ℤ)=(e-j:ℕ) by rw [Nat.cast_sub hj',Nat.cast_add,Nat.cast_one]; ring]
  exact le_rfl

end LengthTheory

namespace MaximalGenerators

variable (G : MaximalGenerators R)

/-- Ring-only constants: the total lengths of Koszul homology and the
first e+1 positive Betti ranks of the residue field. -/
def koszulTotal : ℕ :=
  ∑ j∈range (G.e+1),
    (Module.length R ((tensor G.complex.obj (unitCpx R).obj).homology (-(j:ℤ)))).toNat

/-- The unit-complex value is bounded by the total finite Koszul homology length. -/
theorem baseUnitBound (i : ℕ) : G.baseTheory.value i (unitCpx R) ≤ (G.koszulTotal:ℝ) := by
  change G.length (unitCpx R) (i:ℤ) ≤ _
  by_cases hi : i ≤ G.e
  · unfold length koszulTotal
    let z : ℕ → ℕ := fun j =>
      (Module.length R ((tensor G.complex.obj (unitCpx R).obj).homology (-(j:ℤ)))).toNat
    have hz : z i ≤ ∑ j∈range (G.e+1), z j :=
      single_le_sum (fun j _ => Nat.zero_le (z j)) (mem_range.mpr (by omega))
    exact_mod_cast hz
  · rw [G.baseSingle_vanish _ _ (by omega)]
    positivity

def residueTotal : ℕ :=
  ∑ j∈range (G.e+1), (residueModule R).rank (j+1)

def polynomialDegree : ℕ := (G.e+1)*G.koszulTotal*G.residueTotal

include hb hr hu A in
/-- Apply the finite-stage recurrence to actual Koszul homology and its
successive averages. -/
theorem iter_vanishes
    (killer : ∀ f : ℕ → ℝ, Controlled (envelope (bettiSeq X) r) f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C*(((n+1:ℕ):ℝ)^G.polynomialDegree*r^n)) →
      bettiMean A f=0) :
    vanishes (iterTheory X hb hr hu A G.baseTheory (G.polynomialDegree+2)) G.e := by
  let F := iterTheory X hb hr hu A G.baseTheory
  apply finite_stage_vanishing hr G.polynomialDegree
    (fun a => vanishes (F a) G.e) (fun a => syzProfile X (F a) G.e)
  · intro a n
    exact (F a).nonneg _ _
  · intro i hi
    exact G.baseSingle_vanish _ _ hi
  · intro n
    change G.baseTheory.value ((G.e:ℤ)+1) _ = 0
    exact G.base_resolution_vanish (X.syzygy n) _ (by omega)
  · intro a hV hP
    exact preserve_vanishing X hb hr hu A (F a) G.e G.polynomialDegree killer hV hP
  · intro a hV hV' n
    exact profile_recurrence X hb hr hu A (F a) G.e hV hV' n

include hb hr hu A in
/-- Continued vanishing for D+2 stages contradicts the actual residue
resolution's finite filtration. The decisive lower coefficient is the
binomial arising from the nonzero degree-zero Koszul residue homology. -/
theorem impossible_vanishing (hr1 : 1 ≤ r)
    (V : vanishes (iterTheory X hb hr hu A G.baseTheory (G.polynomialDegree+2)) G.e) :
    False := by
  let F := iterTheory X hb hr hu A G.baseTheory
  let U := fun a i : ℕ => (F a).value i (unitCpx R)/r^i
  let V' := fun a i : ℕ => (F a).value i (residueCpx R)/r^i
  let p := G.polynomialDegree+2
  have hu0 (i : ℕ) : U 0 i ≤ G.koszulTotal := by
    change G.baseTheory.value i (unitCpx R)/r^i ≤ _
    apply (div_le_iff₀ (pow_pos hr i)).mpr
    exact (G.baseUnitBound i).trans (by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 (n := i))
        (Nat.cast_nonneg G.koszulTotal))
  have hv0 : 1 ≤ V' 0 0 := by
    change 1 ≤ G.length (residueCpx R) 0/r^0
    rw [G.baseResidueZero,pow_zero,div_one]
  have hnonneg (a i : ℕ) : 0 ≤ V' a i :=
    div_nonneg ((F a).nonneg _ _) (pow_nonneg hr.le i)
  have hU (a i : ℕ) : U (a+1) i ≤ ∑ j∈range (i+1), U a j := by
    change averageValue X A (F a) i (unitCpx R)/r^i ≤ _
    have h := div_le_div_of_nonneg_right (averageValue_upper X hb hr hu A (F a) i (unitCpx R)) (pow_nonneg hr.le i)
    have he : (∑ j∈range (i+1), r^j*(F a).value ((i:ℤ)-j) (unitCpx R))/r^i =
        ∑ j∈range (i+1), U a j := by
      rw [← normalizedConvolution hr (fun j : ℕ => (F a).value j (unitCpx R)) i]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact h.trans_eq he
  have hV (a i : ℕ) : V' (a+1) i=∑ j∈range (i+1), V' a j := by
    change averageValue X A (F a) i (residueCpx R)/r^i=_
    rw [averageValue_residue X hb hr hu A]
    rw [← normalizedConvolution hr (fun j : ℕ => (F a).value j (residueCpx R)) i]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
  let k := residueModule R
  have hlast : V' p (G.e+1) ≤ ∑ j∈range (G.e+1), (k.rank (j+1):ℝ)*U p (G.e-j) := by
    have h := (F p).residue_successor_bound G.e (V _ (by omega))
    change (F p).value ((G.e+1:ℕ):ℤ) (residueCpx R)/r^(G.e+1) ≤ _
    have h' := div_le_div_of_nonneg_right h (pow_nonneg hr.le (G.e+1))
    refine h'.trans ?_
    rw [sum_div_real]
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ G.e := Nat.le_of_lt_succ (mem_range.mp hj)
    have hc : (0:ℝ) ≤ (k.rank (j+1):ℝ)*(F p).value ((G.e-j:ℕ):ℤ) (unitCpx R) :=
      mul_nonneg (Nat.cast_nonneg _) ((F p).nonneg _ _)
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hj'] at hc ⊢
    have hpow : r^(G.e-j) ≤ r^(G.e+1) := pow_le_pow_right₀ hr1 (by omega)
    exact (div_le_div_of_nonneg_left hc (pow_pos hr _) hpow).trans_eq (by
      simp only [U,Nat.cast_sub hj']; ring)
  have hc := binomial_obstruction G.e p G.koszulTotal G.residueTotal (by omega)
    U V' hu0 hv0 hnonneg hU hV (fun j => k.rank (j+1)) rfl hlast
  change p ≤ G.polynomialDegree at hc
  omega

end MaximalGenerators

end TruthMines.Core.RingTheory.LocalHomological
