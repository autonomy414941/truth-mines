import TruthMines.UnconditionalPrimeGaps.ActiveBackgroundTree

/-!
# Certified `K = 49` Chebyshev Witness and `49`-Fold Background Tube Propagation

Defines the exact `S = 54` dyadic-quantized `K = 49` symmetric Chebyshev profiles `(F49, U49)`
and 1-probe packet `pkt49` (`α = 132/125`, `β = 118/125`, `c_L = 96/125`, `c_H = 48/125`,
`exponents = {9..17}`), proves the general integer Chebyshev antiderivative and rectangular
3-term matrix-convolution `InChebTube` theorems, and certifies `48`-mode `S_R = 88` uniform
polynomial tubes (`radius < 10⁻¹²`) for the `43..49`-fold background powers
`conv0Pow (siteJ1 g49 φ49 0 0) (42 + i)`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Exact `K = 49` (`S = 54`) Dyadic Witness & Probe Packet -/

noncomputable def α49 : ℝ := 132 / 125
noncomputable def β49 : ℝ := 118 / 125
noncomputable def CV49 : ℝ := 96 / 125
noncomputable def cL49 : ℝ := 96 / 125
noncomputable def cH49 : ℝ := 48 / 125

lemma α49_pos : 0 < α49 := by unfold α49; norm_num
lemma β49_pos : 0 < β49 := by unfold β49; norm_num
lemma β49_le_α49 : β49 ≤ α49 := by unfold β49 α49; norm_num
lemma α49_add_β49 : α49 + β49 ≤ 2 := by unfold α49 β49; norm_num
lemma CV49_nonneg : 0 ≤ CV49 := by unfold CV49; norm_num
lemma budget49_le : 2 * α49 + 2 * CV49 ≤ 15 / 4 := by unfold α49 CV49; norm_num

def cg49 : List ℤ :=
[
  19430035445534588, -26955377134151800, 23378055461717984, -19869724483917324, 17412214444538568, -14718291934044120,
  12968805441755256, -10875140746417816, 9657291044154978, -8006073506401978, 7189865624978119, -5861652319821421,
  5352233370401798, -4255350548191495, 3985005474576568, -3047314644951384, 2969774778406762, -2132401892457826,
  2218377024703974, -1431937432033856, 1663746608189008, -889493750813849, 1250458971785914, -471695975742257,
  923670212240050, -173369161556732, 621104611858380, -15647369562933, 292972378733863 ]

def cphis49 : Fin 4 → List ℤ
  | ⟨0, _⟩ =>
    [
      12345947317381416, 7996023281128682, -6146107238190360, 4186695847874610, -3363533426190329, 2144664575997426,
      -1921111007112524, 1084435741535986, -1138198063764276, 319203659518994, -566040640855866, -183299800649,
      -1204784424699720 ]
  | ⟨1, _⟩ =>
    [
      10293059134619060, 9137663947149084, -2275684963361168, 1337542921939132, 2158466286002104, -923405216378249,
      3410620180131492, -1320595912880654, 3299018633764994, 123144833284676, 1911993477875896, 767742519710882,
      6298986350244938 ]
  | ⟨2, _⟩ =>
    [
      5082064154175764, 6854696054709476, -4120663436482528, -3252963579789938, -449363093417984, -3825114851133000,
      -1974858104877764, -2030284188811796, -3538228423152044, -3418122510002036, -1950972438622828, -3636253572461050,
      -13564956891208900 ]
  | ⟨3, _⟩ =>
    [
      4772509854909922, 9141891087548244, 3223343295859488, -419541695653556, 4198070696719936, 1651825003297623,
      2537714138653312, 2739626709129429, 2160836429311072, 5318642004884041, -217165273808864, 5952504510569115,
      12392972411981696 ]

def cHF0_49 : List ℤ :=
[
  -866326545821887232, 547562719072274944, 256731353014878912, 2845662264148706, -5005189475644,
  -1442961623617764, -631808389582951, 155858614803188, 113275959239892 ]

def cHF_49 : Fin 4 → List ℤ
  | ⟨0, _⟩ =>
    [
      -2783543609505520640, 2283699130233747968, -28023272393787392, 701528986317698560, -425456508328550848,
      140002778225468224, 18394769029623704, -45068793517399320, 2168745225619669 ]
  | ⟨1, _⟩ =>
    [
      -513043241595791872, 237770900010021760, 1121837952908069120, -269850664066188064, -110028818180941280,
      82203096054713808, 183934204214863680, 11987391142229360, -32271047008096728 ]
  | ⟨2, _⟩ =>
    [
      -1128660908652848896, 717683788402665856, 789136090994098944, 346002695394670464, -446263709426942016,
      140743472101730144, 262993895633493216, -4791353302141570, -42567836047992552 ]
  | ⟨3, _⟩ =>
    [
      -295120044671765504, -774801932020549376, 1386943594101001216, 28084845032309824, -352300178755749568,
      88585826165532512, 218285619637677600, 21798665512088884, -26200498576084768 ]

def cHU0_49 : List ℤ :=
[
  -1598293698679709184, 1137316012970418304, -429079572582996864, -3054728823092064, -773368313255188,
  -260037578356052, -221108627700306, 59876458304371, 73395518567051 ]

def cHU_49 : Fin 4 → List ℤ
  | ⟨0, _⟩ =>
    [
      -4053862549942120448, 2480068062354618368, -732499834489381376, -98131671273465696, -13047435506511872,
      -74866798767060144, 84554762219709952, -15092828842130896, -38475244070444280 ]
  | ⟨1, _⟩ =>
    [
      -1037144599102576896, 267224205413296384, 1158898053050935808, -626458508613626880, -224406056991196896,
      154297250096489280, 137186800373507648, 12650314013687800, -9098883986033628 ]
  | ⟨2, _⟩ =>
    [
      571941304381697024, -3302066652940028416, 3728522361732306432, -1467711489674011136, -218801848699666400,
      135270434000830960, 94544943837201968, -18945642017926096, -21142909488000624 ]
  | ⟨3, _⟩ =>
    [
      559244545873817600, -2857255917040371712, 3299162223791856640, -1181923651444724736, -175320432186826496,
      86863577305104320, 33282893320872684, -6463467464490445, -3225716840048740 ]

noncomputable def g49 : ℝ → ℝ := evalChebScaled 54 α49 cg49
noncomputable def φ49 : Fin 4 → ℝ → ℝ := fun a => evalChebScaled 54 α49 (cphis49 a)

noncomputable def F49 : (Fin 49 → ℝ) → ℝ :=
  symChebProfile 49 4 54 α49 α49 cg49 cphis49 cHF0_49 cHF_49

noncomputable def U49 : (Fin 49 → ℝ) → ℝ :=
  symChebProfile 49 4 54 α49 β49 cg49 cphis49 cHU0_49 cHU_49

def cStarZ49 : ℤ := 3635000868420048

def cnLZ49 : List ℤ :=
[
  646063485920663936, -599545142071563264, -656196739190251008, -269696298940269632, 229681096127675520,
  612500788114220544, 673793307062486400, 229542117015399040, -871541857134427008 ]

def cnHZ49 : List ℤ :=
[
  -1312003208894574080, 1322175739237374976, 931681779820026240, 112455990726453536, -459222503327981056,
  -676753673546901760, -551753166047723840, -90971536654753728, 718591716233273216 ]

noncomputable def probeL49 : SmoothTruncProbe where
  cutoff := cL49
  cutoff_pos := by unfold cL49; norm_num
  exponents := Finset.Icc 9 17
  exponents_ge_nine := fun _ hj => (Finset.mem_Icc.mp hj).1
  coeff := fun j =>
    if 9 ≤ j ∧ j ≤ 17 then
      ((cnLZ49.getD (j - 9) 0 : ℤ) : ℝ) * ((2 : ℝ)⁻¹ ^ 54) *
        (((j - 1).factorial : ℝ) / (cL49 ^ (j - 1)))
    else 0

noncomputable def probeH49 : SmoothTruncProbe where
  cutoff := cH49
  cutoff_pos := by unfold cH49; norm_num
  exponents := Finset.Icc 9 17
  exponents_ge_nine := fun _ hj => (Finset.mem_Icc.mp hj).1
  coeff := fun j =>
    if 9 ≤ j ∧ j ≤ 17 then
      ((cnHZ49.getD (j - 9) 0 : ℤ) : ℝ) * ((2 : ℝ)⁻¹ ^ 54) *
        (((j - 1).factorial : ℝ) / (cH49 ^ (j - 1)))
    else 0

noncomputable def pkt49 : ProbePacket where
  c_star := (cStarZ49 : ℝ) * ((2 : ℝ)⁻¹ ^ 54)
  numL := 1
  probeL := fun _ => probeL49
  numH := 1
  probeH := fun _ => probeH49

/-! ## Section 2: Kernel-Fast Power-of-Two Scaling, Strict Forcing & `InChebTube` Combinators -/

def fastPow2 (s : ℕ) : ℕ :=
  if s ≤ 256 then 2 ^ s
  else if s < 65536 then ((2 ^ 256) ^ (s / 256)) * (2 ^ (s % 256))
  else (((2 ^ 256) ^ 256) ^ (s / 65536)) * ((2 ^ 256) ^ ((s / 256) % 256)) * (2 ^ (s % 256))

lemma fastPow2_eq (s : ℕ) : fastPow2 s = 2 ^ s := by
  unfold fastPow2
  split_ifs with h1 h2
  · rfl
  · rw [← pow_mul, ← pow_add]; congr 1; omega
  · rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

@[inline] def twoPowZ (s : ℕ) : ℤ := Int.ofNat (fastPow2 s)

lemma twoPowZ_eq (s : ℕ) : twoPowZ s = (2 : ℤ) ^ s := by
  unfold twoPowZ; rw [fastPow2_eq]; simp

attribute [irreducible] fastPow2

def forceIntOpt (z : ℤ) : Option ℤ :=
  match z with
  | .ofNat 0 => some 0
  | .ofNat (m + 1) => some (.ofNat (m + 1))
  | .negSucc 0 => some (.negSucc 0)
  | .negSucc (m + 1) => some (.negSucc (m + 1))

@[simp] lemma forceIntOpt_eq (z : ℤ) : forceIntOpt z = some z := by
  rcases z with (_ | m) | (_ | m) <;> rfl

def forceListOpt : List ℤ → Option (List ℤ)
  | [] => some []
  | z :: zs =>
      match forceIntOpt z with
      | some v =>
          match forceListOpt zs with
          | some vs => some (v :: vs)
          | none => none
      | none => none

@[simp] lemma forceListOpt_eq (zs : List ℤ) : forceListOpt zs = some zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [forceListOpt, ih]

def forceNatOpt (n : ℕ) : Option ℕ :=
  match n with
  | 0 => some 0
  | m + 1 => some (m + 1)

@[simp] lemma forceNatOpt_eq (n : ℕ) : forceNatOpt n = some n := by
  cases n <;> rfl

def forceNatListOpt : List ℕ → Option (List ℕ)
  | [] => some []
  | n :: ns =>
      match forceNatOpt n with
      | some v =>
          match forceNatListOpt ns with
          | some vs => some (v :: vs)
          | none => none
      | none => none

@[simp] lemma forceNatListOpt_eq (ns : List ℕ) : forceNatListOpt ns = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [forceNatListOpt, ih]

def forceColListOpt : List (List ℤ) → Option (List (List ℤ))
  | [] => some []
  | c :: cs =>
      match forceListOpt c with
      | some v =>
          match forceColListOpt cs with
          | some vs => some (v :: vs)
          | none => none
      | none => none

@[simp] lemma forceColListOpt_eq (cs : List (List ℤ)) : forceColListOpt cs = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [forceColListOpt, ih]

def forceMatOpt (m : List (List ℤ) × List ℕ) : Option (List (List ℤ) × List ℕ) :=
  match forceColListOpt m.1, forceNatListOpt m.2 with
  | some cols, some es => some (cols, es)
  | _, _ => none

@[simp] lemma forceMatOpt_eq (m : List (List ℤ) × List ℕ) : forceMatOpt m = some m := by
  rcases m with ⟨cols, es⟩
  simp [forceMatOpt]

def forceTubeOpt (p : List ℤ × ℕ) : Option (List ℤ × ℕ) :=
  match forceListOpt p.1, forceNatOpt p.2 with
  | some c, some e => some (c, e)
  | _, _ => none

@[simp] lemma forceTubeOpt_eq (p : List ℤ × ℕ) : forceTubeOpt p = some p := by
  rcases p with ⟨c, e⟩
  simp [forceTubeOpt]

def forceIntListPairOpt (p : ℤ × List ℤ) : Option (ℤ × List ℤ) :=
  match forceIntOpt p.1, forceListOpt p.2 with
  | some c0, some rev => some (c0, rev)
  | _, _ => none

@[simp] lemma forceIntListPairOpt_eq (p : ℤ × List ℤ) : forceIntListPairOpt p = some p := by
  rcases p with ⟨c0, rev⟩
  simp [forceIntListPairOpt]

def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_ceilDivNat {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  unfold ceilDivNat
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have hle : a ≤ b * ((a + b - 1) / b) := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR, mul_comm]
  exact_mod_cast hle

lemma abs_div_sub_ediv_le_one (A : ℤ) {D : ℕ} (hD : 0 < D) :
    |(A : ℝ) / (D : ℝ) - ((A / (D : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hDZ_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  have hDZ_ne : (D : ℤ) ≠ 0 := hDZ_pos.ne'
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdiv : (D : ℤ) * (A / (D : ℤ)) + A % (D : ℤ) = A := Int.mul_ediv_add_emod A (D : ℤ)
  have hnn : (0 : ℤ) ≤ A % (D : ℤ) := Int.emod_nonneg A hDZ_ne
  have hlt : A % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos A hDZ_pos
  have hdivR : (D : ℝ) * ((A / (D : ℤ) : ℤ) : ℝ) + ((A % (D : ℤ) : ℤ) : ℝ) = (A : ℝ) := by
    exact_mod_cast hdiv
  have hdiff : (A : ℝ) / (D : ℝ) - ((A / (D : ℤ) : ℤ) : ℝ) =
      ((A % (D : ℤ) : ℤ) : ℝ) / (D : ℝ) := by
    field_simp [hDR_pos.ne']
    linarith
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hnn) hDR_pos.le)]
  rw [div_le_one hDR_pos]
  exact_mod_cast hlt.le

lemma InChebTube.of_poly (S : ℕ) (γ : ℝ) (cs : List ℤ) :
    InChebTube S γ cs 0 (evalChebScaled S γ cs) :=
  ⟨continuous_evalChebScaled S γ cs, fun x _ => by simp⟩

lemma InChebTube.mono_eps {S : ℕ} {γ : ℝ} {cs : List ℤ} {e₁ e₂ : ℕ} {f : ℝ → ℝ}
    (h : InChebTube S γ cs e₁ f) (hle : e₁ ≤ e₂) : InChebTube S γ cs e₂ f :=
  ⟨h.1, fun x hx => (h.2 x hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S))⟩

lemma InChebTube.add {S : ℕ} {γ : ℝ} {c₁ c₂ : List ℤ} {e₁ e₂ : ℕ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : InChebTube S γ c₁ e₁ f₁) (h₂ : InChebTube S γ c₂ e₂ f₂) :
    InChebTube S γ (chebAddZ c₁ c₂) (e₁ + e₂) (fun x => f₁ x + f₂ x) := by
  refine ⟨h₁.1.add h₂.1, fun x hx => ?_⟩
  have heq : evalChebScaled S γ (chebAddZ c₁ c₂) x =
      evalChebScaled S γ c₁ x + evalChebScaled S γ c₂ x := by
    unfold evalChebScaled; rw [evalChebZ_chebAddZ]; ring
  rw [heq]
  have hsplit : (f₁ x + f₂ x) - (evalChebScaled S γ c₁ x + evalChebScaled S γ c₂ x) =
      (f₁ x - evalChebScaled S γ c₁ x) + (f₂ x - evalChebScaled S γ c₂ x) := by ring
  rw [hsplit, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2 x hx) (h₂.2 x hx))

lemma InChebTube.scale_int {S : ℕ} {γ : ℝ} {cs : List ℤ} {e : ℕ} {f : ℝ → ℝ}
    (c : ℤ) (h : InChebTube S γ cs e f) :
    InChebTube S γ (chebScaleZ c cs) (c.natAbs * e) (fun x => (c : ℝ) * f x) := by
  refine ⟨continuous_const.mul h.1, fun x hx => ?_⟩
  have heq : evalChebScaled S γ (chebScaleZ c cs) x = (c : ℝ) * evalChebScaled S γ cs x := by
    unfold evalChebScaled; rw [evalChebZ_chebScaleZ]; ring
  rw [heq, ← mul_sub, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 x hx) (Nat.cast_nonneg _)

lemma InChebTube.sup_le {S : ℕ} {γ : ℝ} (hγ : 0 < γ) {cs : List ℤ} {e : ℕ} {f : ℝ → ℝ}
    (h : InChebTube S γ cs e f) {x : ℝ} (hx : x ∈ Icc 0 γ) :
    |f x| ≤ ((chebL1Nat cs + e : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
  set z := 2 * (x / γ) - 1
  have hz1 : -1 ≤ z := by have : 0 ≤ x / γ := div_nonneg hx.1 hγ.le; linarith
  have hz2 : z ≤ 1 := by have : x / γ ≤ 1 := (div_le_one hγ).mpr hx.2; linarith
  have hpoly : |evalChebScaled S γ cs x| ≤ (chebL1Nat cs : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    unfold evalChebScaled
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_evalChebZ_le_l1 hz1 hz2) (by positivity)
  have htri : |f x| ≤ |evalChebScaled S γ cs x| + |f x - evalChebScaled S γ cs x| := by
    have : f x = evalChebScaled S γ cs x + (f x - evalChebScaled S γ cs x) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  rw [Nat.cast_add, add_mul]
  exact htri.trans (add_le_add hpoly (h.2 x hx))

def shiftDownErr (eHi : ℕ) (sh : ℕ) (cHi cLo : List ℤ) : ℕ :=
  ceilDivNat (eHi + chebL1Nat (chebSubZ cHi (chebScaleZ (twoPowZ sh) cLo))) (fastPow2 sh)

lemma InChebTube.shiftDown {γ : ℝ} (hγ : 0 < γ) (S sh : ℕ)
    {cHi : List ℤ} {eHi : ℕ} {f : ℝ → ℝ}
    (h : InChebTube (S + sh) γ cHi eHi f) (cLo : List ℤ) :
    InChebTube S γ cLo (shiftDownErr eHi sh cHi cLo) f := by
  refine ⟨h.1, fun x hx => ?_⟩
  have hsub := abs_evalChebScaled_sub_le hγ S sh cHi cLo hx.1 hx.2
  rw [← twoPowZ_eq sh] at hsub
  have htri : |f x - evalChebScaled S γ cLo x| ≤
      |f x - evalChebScaled (S + sh) γ cHi x| +
        |evalChebScaled (S + sh) γ cHi x - evalChebScaled S γ cLo x| := by
    have : f x - evalChebScaled S γ cLo x =
        (f x - evalChebScaled (S + sh) γ cHi x) +
          (evalChebScaled (S + sh) γ cHi x - evalChebScaled S γ cLo x) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  refine htri.trans ((add_le_add (h.2 x hx) hsub).trans ?_)
  have hrew : ((eHi + chebL1Nat (chebSubZ cHi (chebScaleZ (twoPowZ sh) cLo)) : ℕ) : ℝ) *
      ((2 : ℝ)⁻¹ ^ (S + sh)) =
      (((eHi + chebL1Nat (chebSubZ cHi (chebScaleZ (twoPowZ sh) cLo)) : ℕ) : ℝ) *
        ((2 : ℝ)⁻¹ ^ sh)) * ((2 : ℝ)⁻¹ ^ S) := by
    rw [pow_add]; ring
  rw [← add_mul, ← Nat.cast_add, hrew]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S)
  have h2pos : 0 < fastPow2 sh := by rw [fastPow2_eq]; exact pow_pos (by norm_num) sh
  have h2eq : ((2 : ℝ)⁻¹ ^ sh) = 1 / ((fastPow2 sh : ℕ) : ℝ) := by
    rw [fastPow2_eq, Nat.cast_pow, Nat.cast_ofNat, inv_pow, one_div]
  rw [h2eq, mul_one_div]
  exact le_ceilDivNat h2pos

private lemma abs_evalChebAux_divInt_sub (num : ℤ) {den : ℕ} (hden : 0 < den)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List ℤ) (k : ℕ),
      |((num : ℝ) / (den : ℝ)) * evalChebAux k cs z -
        evalChebAux k (cs.map (fun c => (num * c) / (den : ℤ))) z| ≤ (cs.length : ℝ)
  | [], _ => by simp [evalChebAux]
  | c :: cs, k => by
      simp only [List.map_cons, List.length_cons, evalChebAux]
      have hsplit : ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebT k z + evalChebAux (k + 1) cs z) -
          ((((num * c) / (den : ℤ) : ℤ) : ℝ) * chebT k z +
            evalChebAux (k + 1) (cs.map (fun a => (num * a) / (den : ℤ))) z) =
          ((((num * c : ℤ) : ℝ) / (den : ℝ) - (((num * c) / (den : ℤ) : ℤ) : ℝ)) * chebT k z) +
            (((num : ℝ) / (den : ℝ)) * evalChebAux (k + 1) cs z -
              evalChebAux (k + 1) (cs.map (fun a => (num * a) / (den : ℤ))) z) := by
        push_cast; ring
      rw [hsplit, Nat.cast_add, Nat.cast_one, add_comm (cs.length : ℝ) 1]
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_evalChebAux_divInt_sub num hden hz1 hz2 cs (k + 1)))
      rw [abs_mul]
      calc |((num * c : ℤ) : ℝ) / (den : ℝ) - (((num * c) / (den : ℤ) : ℤ) : ℝ)| * |chebT k z|
          ≤ 1 * 1 := mul_le_mul (abs_div_sub_ediv_le_one (num * c) hden)
              (abs_chebT_le_one hz1 hz2 k) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

lemma InChebTube.divInt {γ : ℝ} (hγ : 0 < γ) {S : ℕ} {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    (h : InChebTube S γ cs eps f) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    InChebTube S γ (cs.map (fun c => (num * c) / (den : ℤ)))
      (ceilDivNat (num.natAbs * eps) den + cs.length)
      (fun x => ((num : ℝ) / (den : ℝ)) * f x) := by
  refine ⟨continuous_const.mul h.1, fun x hx => ?_⟩
  set z := 2 * (x / γ) - 1
  have hz1 : -1 ≤ z := by have : 0 ≤ x / γ := div_nonneg hx.1 hγ.le; linarith
  have hz2 : z ≤ 1 := by have : x / γ ≤ 1 := (div_le_one hγ).mpr hx.2; linarith
  have h1 : |((num : ℝ) / (den : ℝ)) * f x - ((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x| ≤
      (ceilDivNat (num.natAbs * eps) den : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    rw [← mul_sub, abs_mul, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      abs_of_pos (Nat.cast_pos.mpr hden : (0 : ℝ) < (den : ℝ))]
    calc ((num.natAbs : ℝ) / (den : ℝ)) * |f x - evalChebScaled S γ cs x|
        ≤ ((num.natAbs : ℝ) / (den : ℝ)) * ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)) :=
          mul_le_mul_of_nonneg_left (h.2 x hx) (by positivity)
      _ = (((num.natAbs * eps : ℕ) : ℝ) / (den : ℝ)) * ((2 : ℝ)⁻¹ ^ S) := by push_cast; ring
      _ ≤ (ceilDivNat (num.natAbs * eps) den : ℝ) * ((2 : ℝ)⁻¹ ^ S) :=
          mul_le_mul_of_nonneg_right (le_ceilDivNat hden) (by positivity)
  have h2 : |((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x -
      evalChebScaled S γ (cs.map (fun c => (num * c) / (den : ℤ))) x| ≤
      (cs.length : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    unfold evalChebScaled evalChebZ
    have hpull : ((num : ℝ) / (den : ℝ)) * (((2 : ℝ)⁻¹ ^ S) * evalChebAux 0 cs z) -
        ((2 : ℝ)⁻¹ ^ S) * evalChebAux 0 (cs.map (fun c => (num * c) / (den : ℤ))) z =
        (((num : ℝ) / (den : ℝ)) * evalChebAux 0 cs z -
          evalChebAux 0 (cs.map (fun c => (num * c) / (den : ℤ))) z) * ((2 : ℝ)⁻¹ ^ S) := by ring
    rw [hpull, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S)]
    exact mul_le_mul_of_nonneg_right (abs_evalChebAux_divInt_sub num hden hz1 hz2 cs 0) (by positivity)
  have htri : |((num : ℝ) / (den : ℝ)) * f x -
      evalChebScaled S γ (cs.map (fun c => (num * c) / (den : ℤ))) x| ≤
      |((num : ℝ) / (den : ℝ)) * f x - ((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x| +
        |((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x -
          evalChebScaled S γ (cs.map (fun c => (num * c) / (den : ℤ))) x| := by
    have : ((num : ℝ) / (den : ℝ)) * f x -
        evalChebScaled S γ (cs.map (fun c => (num * c) / (den : ℤ))) x =
      (((num : ℝ) / (den : ℝ)) * f x - ((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x) +
        (((num : ℝ) / (den : ℝ)) * evalChebScaled S γ cs x -
          evalChebScaled S γ (cs.map (fun c => (num * c) / (den : ℤ))) x) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  rw [Nat.cast_add, add_mul]
  exact htri.trans (add_le_add h1 h2)

/-! ## Section 3: Certified O(N) Chebyshev Antiderivative `polyIntZ` -/

def polyIntStep (num : ℤ) (den : ℕ) : ℕ → List ℤ → ℤ → List ℤ → (ℤ × List ℤ)
  | _, [], c0, rev_hi => (c0, rev_hi)
  | 0, c :: cs, c0, rev_hi =>
      let q := (num * c) / (den : ℤ)
      polyIntStep num den 1 cs (c0 + q) (q :: rev_hi)
  | 1, c :: cs, c0, rev_hi =>
      let q := (num * c) / ((4 * den : ℕ) : ℤ)
      polyIntStep num den 2 cs (c0 - q) (q :: rev_hi)
  | m + 2, c :: cs, c0, rev_hi =>
      let q_hi := (num * c) / ((2 * (m + 3) * den : ℕ) : ℤ)
      let q_lo := (num * c) / ((2 * (m + 1) * den : ℕ) : ℤ)
      let sgn : ℤ := if (m + 2) % 2 == 0 then 1 else -1
      let q_0  := (num * sgn * c) / (((m + 1) * (m + 3) * den : ℕ) : ℤ)
      match rev_hi with
      | top1 :: top2 :: rest =>
          polyIntStep num den (m + 3) cs (c0 - q_0) (q_hi :: top1 :: (top2 - q_lo) :: rest)
      | _ => (c0, rev_hi)

def finishPolyInt (c0 : ℤ) (rev_hi : List ℤ) : List ℤ :=
  match rev_hi.reverse with
  | [] => [c0]
  | a0 :: rest => (a0 + c0) :: rest

def polyIntZ (num : ℤ) (den : ℕ) (cs : List ℤ) : List ℤ :=
  match forceIntListPairOpt (polyIntStep num den 0 cs 0 [0]) with
  | some res => finishPolyInt res.1 res.2
  | none => []

noncomputable def evalChebAntiderivAux : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: cs, z => (c : ℝ) * chebTAntideriv k z + evalChebAntiderivAux (k + 1) cs z

private lemma evalChebAux_append (ys : List ℤ) (z : ℝ) :
    ∀ (xs : List ℤ) (j : ℕ),
      evalChebAux j (xs ++ ys) z = evalChebAux j xs z + evalChebAux (j + xs.length) ys z
  | [], j => by simp [evalChebAux]
  | x :: xs, j => by
      simp only [List.cons_append, List.length_cons, evalChebAux,
        evalChebAux_append ys z xs (j + 1)]
      have hk : j + 1 + xs.length = j + (xs.length + 1) := by omega
      rw [hk]; ring

private lemma evalChebZ_finishPolyInt (c0 : ℤ) (rev_hi : List ℤ) (z : ℝ) :
    evalChebZ (finishPolyInt c0 rev_hi) z = (c0 : ℝ) + evalChebZ rev_hi.reverse z := by
  unfold finishPolyInt
  cases h : rev_hi.reverse with
  | nil => simp [evalChebZ, evalChebAux, chebT]
  | cons a0 rest =>
      simp only [evalChebZ, evalChebAux, chebT, Int.cast_add]; ring

private lemma polyIntStep_spec (num : ℤ) {den : ℕ} (hden : 0 < den)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List ℤ) (k : ℕ) (c0 : ℤ) (rev_hi : List ℤ),
      rev_hi.length = k + 1 →
      |evalChebZ (finishPolyInt (polyIntStep num den k cs c0 rev_hi).1
          (polyIntStep num den k cs c0 rev_hi).2) z -
        (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
          ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux k cs z)| ≤ (3 * cs.length : ℝ)
  | [], _, c0, rev_hi, _ => by
      simp [polyIntStep, evalChebAntiderivAux, evalChebZ_finishPolyInt]
  | c :: cs, 0, c0, rev_hi, hlen => by
      simp only [polyIntStep, evalChebAntiderivAux, List.length_cons]
      set q : ℤ := (num * c) / (den : ℤ)
      have hih := polyIntStep_spec num hden hz1 hz2 cs 1 (c0 + q) (q :: rev_hi)
        (by simp [hlen])
      have hrev : evalChebZ (q :: rev_hi).reverse z =
          evalChebZ rev_hi.reverse z + (q : ℝ) * chebT 1 z := by
        rw [List.reverse_cons, evalChebZ, evalChebAux_append]
        simp [evalChebZ, evalChebAux, List.length_reverse, hlen]
      have hstep : |(((c0 + q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
          (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
            ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 0 z))| ≤ 3 := by
        rw [hrev]
        have hca0 : chebTAntideriv 0 z = chebT 1 z + 1 := rfl
        rw [hca0]
        set δ : ℝ := ((num * c : ℤ) : ℝ) / (den : ℝ) - (q : ℝ)
        have hδ : |δ| ≤ 1 := abs_div_sub_ediv_le_one (num * c) hden
        have heq : (((c0 + q : ℤ) : ℝ) + (evalChebZ rev_hi.reverse z + (q : ℝ) * chebT 1 z)) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * (chebT 1 z + 1))) =
            -(δ * chebT 1 z + δ) := by
          dsimp [δ]; push_cast; ring
        rw [heq, abs_neg]
        have h1 : |δ * chebT 1 z| ≤ 1 := by
          rw [abs_mul]
          calc |δ| * |chebT 1 z| ≤ 1 * 1 :=
                mul_le_mul hδ (abs_chebT_le_one hz1 hz2 1) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        linarith [abs_add_le (δ * chebT 1 z) δ]
      set F := evalChebZ (finishPolyInt (polyIntStep num den 1 cs (c0 + q) (q :: rev_hi)).1
        (polyIntStep num den 1 cs (c0 + q) (q :: rev_hi)).2) z
      have htri : |F - (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
          ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 0 z + evalChebAntiderivAux 1 cs z))| ≤
          |F - ((((c0 + q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) +
            ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 1 cs z)| +
          |(((c0 + q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 0 z))| := by
        have : F - (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
            ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 0 z + evalChebAntiderivAux 1 cs z)) =
          (F - ((((c0 + q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) +
            ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 1 cs z)) +
          ((((c0 + q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 0 z))) := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      push_cast; linarith
  | c :: cs, 1, c0, rev_hi, hlen => by
      simp only [polyIntStep, evalChebAntiderivAux, List.length_cons]
      set q : ℤ := (num * c) / ((4 * den : ℕ) : ℤ)
      have hih := polyIntStep_spec num hden hz1 hz2 cs 2 (c0 - q) (q :: rev_hi)
        (by simp [hlen])
      have hrev : evalChebZ (q :: rev_hi).reverse z =
          evalChebZ rev_hi.reverse z + (q : ℝ) * chebT 2 z := by
        rw [List.reverse_cons, evalChebZ, evalChebAux_append]
        simp [evalChebZ, evalChebAux, List.length_reverse, hlen]
      have hstep : |(((c0 - q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
          (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
            ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 1 z))| ≤ 3 := by
        rw [hrev]
        have hca1 : chebTAntideriv 1 z = (chebT 2 z - 1) / 4 := rfl
        rw [hca1]
        set δ : ℝ := ((num * c : ℤ) : ℝ) / ((4 * den : ℕ) : ℝ) - (q : ℝ)
        have hδ : |δ| ≤ 1 := abs_div_sub_ediv_le_one (num * c) (by omega : 0 < 4 * den)
        have hden0 : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
        have heq : (((c0 - q : ℤ) : ℝ) + (evalChebZ rev_hi.reverse z + (q : ℝ) * chebT 2 z)) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * ((chebT 2 z - 1) / 4))) =
            -(δ * chebT 2 z - δ) := by
          dsimp [δ]; push_cast; field_simp [hden0]; ring
        rw [heq, abs_neg]
        have h1 : |δ * chebT 2 z| ≤ 1 := by
          rw [abs_mul]
          calc |δ| * |chebT 2 z| ≤ 1 * 1 :=
                mul_le_mul hδ (abs_chebT_le_one hz1 hz2 2) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hsub : |δ * chebT 2 z - δ| ≤ |δ * chebT 2 z| + |δ| := abs_sub _ _
        linarith
      set F := evalChebZ (finishPolyInt (polyIntStep num den 2 cs (c0 - q) (q :: rev_hi)).1
        (polyIntStep num den 2 cs (c0 - q) (q :: rev_hi)).2) z
      have htri : |F - (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
          ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 1 z + evalChebAntiderivAux 2 cs z))| ≤
          |F - ((((c0 - q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) +
            ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 2 cs z)| +
          |(((c0 - q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 1 z))| := by
        have : F - (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
            ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 1 z + evalChebAntiderivAux 2 cs z)) =
          (F - ((((c0 - q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) +
            ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 2 cs z)) +
          ((((c0 - q : ℤ) : ℝ) + evalChebZ (q :: rev_hi).reverse z) -
            (((c0 : ℝ) + evalChebZ rev_hi.reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv 1 z))) := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      push_cast; linarith
  | c :: cs, m + 2, c0, rev_hi, hlen => by
      rcases rev_hi with _ | ⟨top1, _ | ⟨top2, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [polyIntStep, evalChebAntiderivAux, List.length_cons]
        have hrest_len : rest.length = m + 1 := by simp at hlen; omega
        set q_hi : ℤ := (num * c) / ((2 * (m + 3) * den : ℕ) : ℤ)
        set q_lo : ℤ := (num * c) / ((2 * (m + 1) * den : ℕ) : ℤ)
        set sgn : ℤ := if (m + 2) % 2 == 0 then 1 else -1
        set q_0  : ℤ := (num * sgn * c) / (((m + 1) * (m + 3) * den : ℕ) : ℤ)
        set rev' : List ℤ := q_hi :: top1 :: (top2 - q_lo) :: rest
        have hih := polyIntStep_spec num hden hz1 hz2 cs (m + 3) (c0 - q_0) rev'
          (by simp [rev', hrest_len])
        have hrev_old : evalChebZ (top1 :: top2 :: rest).reverse z =
            evalChebAux 0 rest.reverse z + (top2 : ℝ) * chebT (m + 1) z + (top1 : ℝ) * chebT (m + 2) z := by
          have hr : (top1 :: top2 :: rest).reverse = rest.reverse ++ [top2, top1] := by simp
          rw [hr, evalChebZ, evalChebAux_append]
          simp [evalChebAux, List.length_reverse, hrest_len]; ring
        have hrev_new : evalChebZ rev'.reverse z =
            evalChebAux 0 rest.reverse z + ((top2 - q_lo : ℤ) : ℝ) * chebT (m + 1) z +
              (top1 : ℝ) * chebT (m + 2) z + (q_hi : ℝ) * chebT (m + 3) z := by
          have hr : rev'.reverse = rest.reverse ++ [top2 - q_lo, top1, q_hi] := by simp [rev']
          rw [hr, evalChebZ, evalChebAux_append]
          simp [evalChebAux, List.length_reverse, hrest_len]
          have hm2 : m + 1 + 1 = m + 2 := by omega
          have hm3 : m + 1 + 1 + 1 = m + 3 := by omega
          rw [hm2, hm3]; ring
        have hsgn_eq : (sgn : ℝ) = (-1 : ℝ) ^ (m + 2) := by
          dsimp [sgn]
          rcases Nat.even_or_odd' (m + 2) with ⟨t, ht | ht⟩
          · have hmod : ((m + 2) % 2 == 0) = true := by simp [ht]
            simp only [hmod, ↓reduceIte]; rw [ht, pow_mul, neg_one_sq, one_pow]; norm_num
          · have hmod : ((m + 2) % 2 == 0) = false := by simp [ht]
            rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ht, pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
        have hstep : |(((c0 - q_0 : ℤ) : ℝ) + evalChebZ rev'.reverse z) -
            (((c0 : ℝ) + evalChebZ (top1 :: top2 :: rest).reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv (m + 2) z))| ≤ 3 := by
          rw [hrev_new, hrev_old]
          have hcam : chebTAntideriv (m + 2) z =
              chebT (m + 3) z / (2 * ((m + 3 : ℕ) : ℝ)) -
                chebT (m + 1) z / (2 * ((m + 1 : ℕ) : ℝ)) -
                ((-1 : ℝ) ^ (m + 2) / (((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) * 1 := rfl
          rw [hcam, ← hsgn_eq]
          set δ_hi : ℝ := ((num * c : ℤ) : ℝ) / ((2 * (m + 3) * den : ℕ) : ℝ) - (q_hi : ℝ)
          set δ_lo : ℝ := ((num * c : ℤ) : ℝ) / ((2 * (m + 1) * den : ℕ) : ℝ) - (q_lo : ℝ)
          set δ_0  : ℝ := ((num * sgn * c : ℤ) : ℝ) / (((m + 1) * (m + 3) * den : ℕ) : ℝ) - (q_0 : ℝ)
          have hδ_hi : |δ_hi| ≤ 1 := abs_div_sub_ediv_le_one (num * c) (Nat.mul_pos (by omega) hden)
          have hδ_lo : |δ_lo| ≤ 1 := abs_div_sub_ediv_le_one (num * c) (Nat.mul_pos (by omega) hden)
          have hδ_0  : |δ_0| ≤ 1 := abs_div_sub_ediv_le_one (num * sgn * c) (Nat.mul_pos (by positivity) hden)
          have hden0 : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
          have hm1_0 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          have hm3_0 : (((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
          have heq : (((c0 - q_0 : ℤ) : ℝ) +
              (evalChebAux 0 rest.reverse z + ((top2 - q_lo : ℤ) : ℝ) * chebT (m + 1) z +
                (top1 : ℝ) * chebT (m + 2) z + (q_hi : ℝ) * chebT (m + 3) z)) -
              (((c0 : ℝ) + (evalChebAux 0 rest.reverse z + (top2 : ℝ) * chebT (m + 1) z +
                (top1 : ℝ) * chebT (m + 2) z)) +
                ((num : ℝ) / (den : ℝ)) * ((c : ℝ) *
                  (chebT (m + 3) z / (2 * ((m + 3 : ℕ) : ℝ)) -
                    chebT (m + 1) z / (2 * ((m + 1 : ℕ) : ℝ)) -
                    ((sgn : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) * 1))) =
              -(δ_hi * chebT (m + 3) z - δ_lo * chebT (m + 1) z - δ_0) := by
            dsimp [δ_hi, δ_lo, δ_0]
            push_cast
            field_simp [hden0, hm1_0, hm3_0]
            ring
          rw [heq, abs_neg]
          have h1 : |δ_hi * chebT (m + 3) z| ≤ 1 := by
            rw [abs_mul]
            calc |δ_hi| * |chebT (m + 3) z| ≤ 1 * 1 :=
                  mul_le_mul hδ_hi (abs_chebT_le_one hz1 hz2 (m + 3)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h2 : |δ_lo * chebT (m + 1) z| ≤ 1 := by
            rw [abs_mul]
            calc |δ_lo| * |chebT (m + 1) z| ≤ 1 * 1 :=
                  mul_le_mul hδ_lo (abs_chebT_le_one hz1 hz2 (m + 1)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hs1 : |δ_hi * chebT (m + 3) z - δ_lo * chebT (m + 1) z - δ_0| ≤
              |δ_hi * chebT (m + 3) z - δ_lo * chebT (m + 1) z| + |δ_0| := abs_sub _ _
          have hs2 : |δ_hi * chebT (m + 3) z - δ_lo * chebT (m + 1) z| ≤
              |δ_hi * chebT (m + 3) z| + |δ_lo * chebT (m + 1) z| := abs_sub _ _
          linarith
        set F := evalChebZ (finishPolyInt (polyIntStep num den (m + 3) cs (c0 - q_0) rev').1
          (polyIntStep num den (m + 3) cs (c0 - q_0) rev').2) z
        have htri : |F - (((c0 : ℝ) + evalChebZ (top1 :: top2 :: rest).reverse z) +
            ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv (m + 2) z +
              evalChebAntiderivAux (m + 3) cs z))| ≤
            |F - ((((c0 - q_0 : ℤ) : ℝ) + evalChebZ rev'.reverse z) +
              ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux (m + 3) cs z)| +
            |(((c0 - q_0 : ℤ) : ℝ) + evalChebZ rev'.reverse z) -
              (((c0 : ℝ) + evalChebZ (top1 :: top2 :: rest).reverse z) +
                ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv (m + 2) z))| := by
          have : F - (((c0 : ℝ) + evalChebZ (top1 :: top2 :: rest).reverse z) +
              ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv (m + 2) z +
                evalChebAntiderivAux (m + 3) cs z)) =
            (F - ((((c0 - q_0 : ℤ) : ℝ) + evalChebZ rev'.reverse z) +
              ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux (m + 3) cs z)) +
            ((((c0 - q_0 : ℤ) : ℝ) + evalChebZ rev'.reverse z) -
              (((c0 : ℝ) + evalChebZ (top1 :: top2 :: rest).reverse z) +
                ((num : ℝ) / (den : ℝ)) * ((c : ℝ) * chebTAntideriv (m + 2) z))) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        push_cast; linarith

private lemma integral_evalChebAux_scaled {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    ∀ (cs : List ℤ) (k : ℕ),
      (∫ x in (0 : ℝ)..τ, evalChebAux k cs (2 * (x / γ) - 1)) =
        (γ / 2) * evalChebAntiderivAux k cs (2 * (τ / γ) - 1)
  | [], _ => by simp [evalChebAux, evalChebAntiderivAux]
  | c :: cs, k => by
      simp only [evalChebAux, evalChebAntiderivAux]
      have hlin : Continuous (fun x : ℝ => 2 * (x / γ) - 1) :=
        (continuous_const.mul (continuous_id.div_const γ)).sub continuous_const
      have h1 : IntervalIntegrable (fun x => (c : ℝ) * chebT k (2 * (x / γ) - 1)) volume 0 τ :=
        (continuous_const.mul ((continuous_chebT k).comp hlin)).intervalIntegrable 0 τ
      have h2 : IntervalIntegrable (fun x => evalChebAux (k + 1) cs (2 * (x / γ) - 1)) volume 0 τ :=
        ((continuous_evalChebAux (k + 1) cs).comp hlin).intervalIntegrable 0 τ
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        integral_chebT_scaled hγ k τ, integral_evalChebAux_scaled hγ τ cs (k + 1)]
      ring

theorem inChebTube_polyIntZ {γ : ℝ} (hγ : 0 < γ) {S : ℕ} {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    (hf : InChebTube S γ cs eps f) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    InChebTube S γ (polyIntZ num den cs)
      (ceilDivNat (2 * num.natAbs * eps) den + 3 * cs.length)
      (fun τ => (((num : ℝ) / (den : ℝ)) * (2 / γ)) * ∫ s in (0 : ℝ)..τ, f s) := by
  have hcont_int : Continuous (fun τ : ℝ => ∫ s in (0 : ℝ)..τ, f s) :=
    intervalIntegral.continuous_primitive (fun a b => hf.1.intervalIntegrable a b) 0
  refine ⟨continuous_const.mul hcont_int, fun τ hτ => ?_⟩
  set z := 2 * (τ / γ) - 1
  have hz1 : -1 ≤ z := by have : 0 ≤ τ / γ := div_nonneg hτ.1 hγ.le; linarith
  have hz2 : z ≤ 1 := by have : τ / γ ≤ 1 := (div_le_one hγ).mpr hτ.2; linarith
  have hpoly_int : (((num : ℝ) / (den : ℝ)) * (2 / γ)) *
      (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s) =
      ((2 : ℝ)⁻¹ ^ S) * (((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 0 cs z) := by
    unfold evalChebScaled evalChebZ
    rw [intervalIntegral.integral_const_mul, integral_evalChebAux_scaled hγ τ cs 0]
    have hz_def : 2 * (τ / γ) - 1 = z := rfl
    rw [hz_def]
    field_simp [hγ.ne']
  have h1 : |(((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, f s) -
      (((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s)| ≤
      (ceilDivNat (2 * num.natAbs * eps) den : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hf.1.intervalIntegrable 0 τ)
      ((continuous_evalChebScaled S γ cs).intervalIntegrable 0 τ), abs_mul]
    have habs_int : |∫ s in (0 : ℝ)..τ, (f s - evalChebScaled S γ cs s)| ≤
        γ * ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)) := by
      calc |∫ s in (0 : ℝ)..τ, (f s - evalChebScaled S γ cs s)|
          ≤ ∫ s in (0 : ℝ)..τ, |f s - evalChebScaled S γ cs s| :=
            intervalIntegral.abs_integral_le_integral_abs hτ.1
        _ ≤ ∫ _ in (0 : ℝ)..τ, ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)) :=
            intervalIntegral.integral_mono_on hτ.1
              ((hf.1.sub (continuous_evalChebScaled S γ cs)).abs.intervalIntegrable 0 τ)
              intervalIntegrable_const
              (fun s hs => hf.2 s ⟨hs.1, hs.2.trans hτ.2⟩)
        _ = τ * ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ γ * ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)) :=
            mul_le_mul_of_nonneg_right hτ.2 (by positivity)
    have hcoeff : |((num : ℝ) / (den : ℝ)) * (2 / γ)| =
        ((2 * (num.natAbs : ℝ)) / (den : ℝ)) / γ := by
      rw [abs_mul, abs_div, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_pos (Nat.cast_pos.mpr hden : (0 : ℝ) < (den : ℝ)),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hγ]
      ring
    rw [hcoeff]
    calc (((2 * (num.natAbs : ℝ)) / (den : ℝ)) / γ) *
            |∫ s in (0 : ℝ)..τ, (f s - evalChebScaled S γ cs s)|
        ≤ (((2 * (num.natAbs : ℝ)) / (den : ℝ)) / γ) * (γ * ((eps : ℝ) * ((2 : ℝ)⁻¹ ^ S))) :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
      _ = (((2 * num.natAbs * eps : ℕ) : ℝ) / (den : ℝ)) * ((2 : ℝ)⁻¹ ^ S) := by
          push_cast; field_simp [hγ.ne']
      _ ≤ (ceilDivNat (2 * num.natAbs * eps) den : ℝ) * ((2 : ℝ)⁻¹ ^ S) :=
          mul_le_mul_of_nonneg_right (le_ceilDivNat hden) (by positivity)
  have h2 : |(((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s) -
      evalChebScaled S γ (polyIntZ num den cs) τ| ≤
      ((3 * cs.length : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    rw [hpoly_int]
    unfold evalChebScaled
    simp only [polyIntZ, forceIntListPairOpt_eq]
    have hspec := polyIntStep_spec num hden hz1 hz2 cs 0 0 [0] rfl
    have hz0 : ((0 : ℤ) : ℝ) + evalChebZ [0].reverse z = 0 := by simp [evalChebZ, evalChebAux]
    rw [hz0, zero_add] at hspec
    have hpull : ((2 : ℝ)⁻¹ ^ S) * (((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 0 cs z) -
        ((2 : ℝ)⁻¹ ^ S) * evalChebZ (finishPolyInt (polyIntStep num den 0 cs 0 [0]).1
          (polyIntStep num den 0 cs 0 [0]).2) z =
        -((evalChebZ (finishPolyInt (polyIntStep num den 0 cs 0 [0]).1
            (polyIntStep num den 0 cs 0 [0]).2) z -
          ((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 0 cs z) * ((2 : ℝ)⁻¹ ^ S)) := by ring
    change |((2 : ℝ)⁻¹ ^ S) * (((num : ℝ) / (den : ℝ)) * evalChebAntiderivAux 0 cs z) -
        ((2 : ℝ)⁻¹ ^ S) * evalChebZ (finishPolyInt (polyIntStep num den 0 cs 0 [0]).1
          (polyIntStep num den 0 cs 0 [0]).2) z| ≤ _
    rw [hpull, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S), Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hspec (by positivity)
  have htri : |(((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, f s) -
      evalChebScaled S γ (polyIntZ num den cs) τ| ≤
      |(((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, f s) -
        (((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s)| +
      |(((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s) -
        evalChebScaled S γ (polyIntZ num den cs) τ| := by
    have : (((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, f s) -
        evalChebScaled S γ (polyIntZ num den cs) τ =
      ((((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, f s) -
        (((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s)) +
      ((((num : ℝ) / (den : ℝ)) * (2 / γ)) * (∫ s in (0 : ℝ)..τ, evalChebScaled S γ cs s) -
        evalChebScaled S γ (polyIntZ num den cs) τ) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  rw [Nat.cast_add, add_mul]
  exact htri.trans (add_le_add h1 h2)

lemma evalChebAux_at_one : ∀ (cs : List ℤ) (k : ℕ), evalChebAux k cs 1 = ((cs.sum : ℤ) : ℝ)
  | [], _ => by simp [evalChebAux]
  | c :: cs, k => by
      simp [evalChebAux, chebT_at_one, evalChebAux_at_one cs (k + 1)]

lemma evalChebZ_at_one (cs : List ℤ) : evalChebZ cs 1 = ((cs.sum : ℤ) : ℝ) :=
  evalChebAux_at_one cs 0

lemma integral_evalChebScaled_full_le {γ : ℝ} (hγ : 0 < γ) (S : ℕ) (cs : List ℤ)
    {num : ℤ} {den : ℕ} (hden : 0 < den) (hγ_half : (num : ℝ) / (den : ℝ) = γ / 2) :
    (∫ s in (0 : ℝ)..γ, evalChebScaled S γ cs s) ≤
      (((max 0 (polyIntZ num den cs).sum).toNat + 3 * cs.length : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
  have htube := inChebTube_polyIntZ hγ (InChebTube.of_poly S γ cs) num hden
  have h1 : (((num : ℝ) / (den : ℝ)) * (2 / γ)) = 1 := by
    rw [hγ_half]; field_simp [hγ.ne']
  have hpt := htube.2 γ ⟨hγ.le, le_rfl⟩
  dsimp only at hpt
  rw [h1, one_mul] at hpt
  simp only [Nat.mul_zero, ceilDivNat, Nat.zero_add] at hpt
  have h0 : (den - 1) / den = 0 := Nat.div_eq_of_lt (by omega)
  rw [h0, zero_add] at hpt
  have hat1 : evalChebScaled S γ (polyIntZ num den cs) γ =
      (((polyIntZ num den cs).sum : ℤ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    unfold evalChebScaled
    rw [div_self hγ.ne', show (2 : ℝ) * 1 - 1 = 1 by norm_num, evalChebZ_at_one, mul_comm]
  rw [hat1] at hpt
  have hle_sum : (((polyIntZ num den cs).sum : ℤ) : ℝ) ≤
      (((max 0 (polyIntZ num den cs).sum).toNat : ℕ) : ℝ) := by
    have hmax_nn : (0 : ℤ) ≤ max 0 (polyIntZ num den cs).sum := le_max_left 0 _
    have hto : ((max 0 (polyIntZ num den cs).sum).toNat : ℤ) = max 0 (polyIntZ num den cs).sum :=
      Int.toNat_of_nonneg hmax_nn
    have hleZ : (polyIntZ num den cs).sum ≤ ((max 0 (polyIntZ num den cs).sum).toNat : ℤ) := by
      rw [hto]; exact le_max_right 0 _
    exact_mod_cast hleZ
  have habs := (le_abs_self _).trans hpt
  rw [Nat.cast_add, add_mul]
  linarith [mul_le_mul_of_nonneg_right hle_sum (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S)]

/-! ## Section 4: Certified Rectangular 3-Term Matrix Convolution (`buildRectMat`, `applyRectConv`) -/

def padTakeZ (n : ℕ) (cs : List ℤ) : List ℤ :=
  match n, cs with
  | 0, _ => []
  | m + 1, [] => 0 :: padTakeZ m []
  | m + 1, x :: xs => x :: padTakeZ m xs

def buildColsRec (sh : ℤ) (padSh nRows : ℕ) :
    ℕ → ℕ → (List ℤ × ℕ) → (List ℤ × ℕ) → (List ℤ × ℕ) → (List (List ℤ) × List ℕ)
  | 0, _, _, _, _ => ([], [])
  | fuel + 1, k, (col0, e0), (p2, ep2), (p1, ep1) =>
      let ti := polyIntZ ((2 * (k + 3) : ℕ) : ℤ) 1 p1
      let ri := 4 * (k + 3) * ep1 + 3 * p1.length
      let sgn : ℤ := if (k + 2) % 2 == 0 then 2 else -2
      let t_a := p2.map (fun a => ((((k + 3 : ℕ) : ℤ) * a) / ((k + 1 : ℕ) : ℤ)))
      let t_b := col0.map (fun b => ((sgn * b) / ((k + 1 : ℕ) : ℤ)))
      let ecur := ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
        ceilDivNat (2 * e0) (k + 1) + col0.length + ri
      match forceListOpt (chebAddZ (chebAddZ t_a t_b) ti), forceNatOpt ecur with
      | some cur, some ec =>
          match forceListOpt ((padTakeZ nRows cur).map (· / sh)) with
          | some cLo =>
              match forceNatOpt (shiftDownErr ec padSh cur cLo) with
              | some eLo =>
                  match forceMatOpt (buildColsRec sh padSh nRows fuel (k + 1) (col0, e0) (p1, ep1) (cur, ec)) with
                  | some rest => (cLo :: rest.1, eLo :: rest.2)
                  | none => ([], [])
              | none => ([], [])
          | none => ([], [])
      | _, _ => ([], [])

def buildRectMat (j88 : List ℤ) (nCols nRows padSh : ℕ) : List (List ℤ) × List ℕ :=
  match forceIntOpt (twoPowZ padSh) with
  | some sh =>
      let jPad := chebScaleZ sh j88
      match forceListOpt (polyIntZ 66 125 jPad) with
      | some col0 =>
          let e0 := 3 * jPad.length
          let t1 := polyIntZ 1 1 col0
          let r1 := 2 * e0 + 3 * col0.length
          match forceListOpt (chebAddZ (chebScaleZ (-1) col0) t1) with
          | some col1 =>
              let e1 := e0 + r1
              let t2 := polyIntZ 4 1 col1
              let r2 := 8 * e1 + 3 * col1.length
              match forceListOpt (chebAddZ col0 t2) with
              | some col2 =>
                  let e2 := e0 + r2
                  match forceListOpt ((padTakeZ nRows col0).map (· / sh)),
                        forceListOpt ((padTakeZ nRows col1).map (· / sh)),
                        forceListOpt ((padTakeZ nRows col2).map (· / sh)),
                        forceNatOpt e0, forceNatOpt e1, forceNatOpt e2 with
                  | some c0Lo, some c1Lo, some c2Lo, some ef0, some ef1, some ef2 =>
                      match forceNatOpt (shiftDownErr ef0 padSh col0 c0Lo),
                            forceNatOpt (shiftDownErr ef1 padSh col1 c1Lo),
                            forceNatOpt (shiftDownErr ef2 padSh col2 c2Lo) with
                      | some e0Lo, some e1Lo, some e2Lo =>
                          match forceMatOpt (buildColsRec sh padSh nRows (nCols - 3) 0
                            (col0, ef0) (col1, ef1) (col2, ef2)) with
                          | some tail =>
                              ((c0Lo :: c1Lo :: c2Lo :: tail.1).take nCols,
                               (e0Lo :: e1Lo :: e2Lo :: tail.2).take nCols)
                          | none => ([], [])
                      | _, _, _ => ([], [])
                  | _, _, _, _, _, _ => ([], [])
              | none => ([], [])
          | none => ([], [])
      | none => ([], [])
  | none => ([], [])

def AllColsValid (S : ℕ) (J : ℝ → ℝ) : ℕ → List (List ℤ) → List ℕ → Prop
  | _, [], [] => True
  | k, col :: cols, e :: es =>
      InChebTube S α49 col e (conv0 J (chebScaledBasis α49 k)) ∧ AllColsValid S J (k + 1) cols es
  | _, _, _ => False

private lemma allColsValid_take (S : ℕ) (J : ℝ → ℝ) :
    ∀ (n k : ℕ) (cols : List (List ℤ)) (es : List ℕ),
      AllColsValid S J k cols es → AllColsValid S J k (cols.take n) (es.take n)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, [], [], _ => trivial
  | _ + 1, _, _ :: _, [], h => nomatch h
  | _ + 1, _, [], _ :: _, h => nomatch h
  | n + 1, k, _col :: cols, _e :: es, ⟨hhead, htail⟩ =>
      ⟨hhead, allColsValid_take S J n (k + 1) cols es htail⟩

private lemma inChebTube_of_nonneg_eq {S : ℕ} {cs : List ℤ} {e : ℕ} {f g : ℝ → ℝ}
    (hf : InChebTube S α49 cs e f) (hg_cont : Continuous g)
    (heq : ∀ τ : ℝ, 0 ≤ τ → g τ = f τ) : InChebTube S α49 cs e g :=
  ⟨hg_cont, fun τ hτ => by rw [heq τ hτ.1]; exact hf.2 τ hτ⟩

private lemma continuous_conv0_left {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv0 f g) :=
  continuous_conv0 hf hg

private lemma buildColsRec_valid (j88 : List ℤ) (padSh nRows : ℕ) :
    let J := evalChebScaled 88 α49 j88
    ∀ (fuel k : ℕ) (col0 : List ℤ) (e0 : ℕ) (p2 : List ℤ) (ep2 : ℕ) (p1 : List ℤ) (ep1 : ℕ),
      InChebTube (88 + padSh) α49 col0 e0 (conv0 J (chebScaledBasis α49 0)) →
      InChebTube (88 + padSh) α49 p2 ep2 (conv0 J (chebScaledBasis α49 (k + 1))) →
      InChebTube (88 + padSh) α49 p1 ep1 (conv0 J (chebScaledBasis α49 (k + 2))) →
      AllColsValid 88 J (k + 3)
        (buildColsRec (twoPowZ padSh) padSh nRows fuel k (col0, e0) (p2, ep2) (p1, ep1)).1
        (buildColsRec (twoPowZ padSh) padSh nRows fuel k (col0, e0) (p2, ep2) (p1, ep1)).2 := by
  intro J fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
      intro k col0 e0 p2 ep2 p1 ep1 h0 hp2 hp1
      have hJ_cont : Continuous J := continuous_evalChebScaled 88 α49 j88
      simp only [buildColsRec, forceListOpt_eq, forceNatOpt_eq, forceMatOpt_eq]
      set ti := polyIntZ ((2 * (k + 3) : ℕ) : ℤ) 1 p1
      set sgn : ℤ := if (k + 2) % 2 == 0 then 2 else -2
      have h_ti0 := inChebTube_polyIntZ α49_pos hp1 ((2 * (k + 3) : ℕ) : ℤ) zero_lt_one
      have h_ti_err : ceilDivNat (2 * ((2 * (k + 3) : ℕ) : ℤ).natAbs * ep1) 1 + 3 * p1.length =
          4 * (k + 3) * ep1 + 3 * p1.length := by
        simp only [ceilDivNat, Int.natAbs_natCast, Nat.add_sub_cancel, Nat.div_one]
        ring
      rw [h_ti_err] at h_ti0
      have h_a := hp2.divInt α49_pos ((k + 3 : ℕ) : ℤ) (Nat.succ_pos k)
      have h_a_err : ceilDivNat (((k + 3 : ℕ) : ℤ).natAbs * ep2) (k + 1) + p2.length =
          ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length := by
        simp only [Int.natAbs_natCast]
      rw [h_a_err] at h_a
      have hsgn_abs : sgn.natAbs = 2 := by
        dsimp only [sgn]; split_ifs <;> rfl
      have h_b := h0.divInt α49_pos sgn (Nat.succ_pos k)
      rw [hsgn_abs] at h_b
      have h_sum := (h_a.add h_b).add h_ti0
      have hsgn_val : (sgn : ℝ) = (-1 : ℝ) ^ (k + 2) * 2 := by
        dsimp [sgn]
        rcases Nat.even_or_odd' (k + 2) with ⟨t, ht | ht⟩
        · have hm : ((k + 2) % 2 == 0) = true := by simp [ht]
          simp only [hm, ↓reduceIte]; rw [ht, pow_mul, neg_one_sq, one_pow]; norm_num
        · have hm : ((k + 2) % 2 == 0) = false := by simp [ht]
          rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ht, pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
      have hcur : InChebTube (88 + padSh) α49
          (chebAddZ (chebAddZ (p2.map (fun a => ((((k + 3 : ℕ) : ℤ) * a) / ((k + 1 : ℕ) : ℤ))))
            (col0.map (fun b => ((sgn * b) / ((k + 1 : ℕ) : ℤ))))) ti)
          (ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
            ceilDivNat (2 * e0) (k + 1) + col0.length + (4 * (k + 3) * ep1 + 3 * p1.length))
          (conv0 J (chebScaledBasis α49 (k + 3))) := by
        have herr_assoc : (ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
            (ceilDivNat (2 * e0) (k + 1) + col0.length)) + (4 * (k + 3) * ep1 + 3 * p1.length) =
          ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
            ceilDivNat (2 * e0) (k + 1) + col0.length + (4 * (k + 3) * ep1 + 3 * p1.length) := by
          omega
        rw [← herr_assoc]
        refine inChebTube_of_nonneg_eq h_sum
          (continuous_conv0_left hJ_cont (continuous_chebScaledBasis α49 (k + 3))) (fun τ hτ => ?_)
        rw [conv0_chebScaledBasis_add_three hJ_cont α49_pos k hτ, hsgn_val]
        push_cast; ring
      refine ⟨hcur.shiftDown α49_pos 88 padSh _, ih (k + 1) col0 e0 p1 ep1 _ _ h0 hp1 hcur⟩

theorem inChebTube_buildRectMat (j88 : List ℤ) (nCols nRows padSh : ℕ) :
    AllColsValid 88 (evalChebScaled 88 α49 j88) 0
      (buildRectMat j88 nCols nRows padSh).1
      (buildRectMat j88 nCols nRows padSh).2 := by
  set J := evalChebScaled 88 α49 j88
  have hJ_cont : Continuous J := continuous_evalChebScaled 88 α49 j88
  simp only [buildRectMat, forceIntOpt_eq, forceListOpt_eq, forceNatOpt_eq, forceMatOpt_eq]
  set sh := twoPowZ padSh
  have hJ_pad : InChebTube (88 + padSh) α49 (chebScaleZ sh j88) 0 J := by
    refine ⟨hJ_cont, fun x _ => ?_⟩
    have heq : evalChebScaled (88 + padSh) α49 (chebScaleZ sh j88) x = J x := by
      dsimp [J, sh]; unfold evalChebScaled
      rw [evalChebZ_chebScaleZ, twoPowZ_eq, pow_add]
      push_cast
      have h2 : ((2 : ℝ)⁻¹ ^ padSh) * ((2 : ℝ) ^ padSh) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ padSh) * ((2 : ℝ) ^ padSh * evalChebZ j88 (2 * (x / α49) - 1))
          = ((2 : ℝ)⁻¹ ^ 88) * (((2 : ℝ)⁻¹ ^ padSh * (2 : ℝ) ^ padSh) *
              evalChebZ j88 (2 * (x / α49) - 1)) := by ring
        _ = ((2 : ℝ)⁻¹ ^ 88) * evalChebZ j88 (2 * (x / α49) - 1) := by rw [h2, one_mul]
    rw [heq, sub_self, abs_zero]; positivity
  have h0_raw := inChebTube_polyIntZ α49_pos hJ_pad 66 (by norm_num : 0 < 125)
  have h0_err : ceilDivNat (2 * (66 : ℤ).natAbs * 0) 125 + 3 * (chebScaleZ sh j88).length =
      3 * (chebScaleZ sh j88).length := by simp [ceilDivNat]
  rw [h0_err] at h0_raw
  have hcol0 : InChebTube (88 + padSh) α49 (polyIntZ 66 125 (chebScaleZ sh j88))
      (3 * (chebScaleZ sh j88).length) (conv0 J (chebScaledBasis α49 0)) := by
    refine inChebTube_of_nonneg_eq h0_raw
      (continuous_conv0_left hJ_cont (continuous_chebScaledBasis α49 0)) (fun τ _ => ?_)
    rw [conv0_chebScaledBasis_zero]
    unfold α49; norm_num
  set col0 := polyIntZ 66 125 (chebScaleZ sh j88)
  set e0 := 3 * (chebScaleZ sh j88).length
  have ht1 := inChebTube_polyIntZ α49_pos hcol0 1 zero_lt_one
  have ht1_err : ceilDivNat (2 * (1 : ℤ).natAbs * e0) 1 + 3 * col0.length =
      2 * e0 + 3 * col0.length := by
    simp [ceilDivNat]
  rw [ht1_err] at ht1
  have hneg0 := hcol0.scale_int (-1)
  have hneg0_err : (-1 : ℤ).natAbs * e0 = e0 := by simp
  rw [hneg0_err] at hneg0
  have hcol1 : InChebTube (88 + padSh) α49
      (chebAddZ (chebScaleZ (-1) col0) (polyIntZ 1 1 col0))
      (e0 + (2 * e0 + 3 * col0.length)) (conv0 J (chebScaledBasis α49 1)) := by
    refine inChebTube_of_nonneg_eq (hneg0.add ht1)
      (continuous_conv0_left hJ_cont (continuous_chebScaledBasis α49 1)) (fun τ hτ => ?_)
    rw [conv0_chebScaledBasis_one hJ_cont α49_pos hτ]
    push_cast; ring
  set col1 := chebAddZ (chebScaleZ (-1) col0) (polyIntZ 1 1 col0)
  set e1 := e0 + (2 * e0 + 3 * col0.length)
  have ht2 := inChebTube_polyIntZ α49_pos hcol1 4 zero_lt_one
  have ht2_err : ceilDivNat (2 * (4 : ℤ).natAbs * e1) 1 + 3 * col1.length =
      8 * e1 + 3 * col1.length := by
    simp only [ceilDivNat, Nat.add_sub_cancel, Nat.div_one]; ring
  rw [ht2_err] at ht2
  have hcol2 : InChebTube (88 + padSh) α49 (chebAddZ col0 (polyIntZ 4 1 col1))
      (e0 + (8 * e1 + 3 * col1.length)) (conv0 J (chebScaledBasis α49 2)) := by
    refine inChebTube_of_nonneg_eq (hcol0.add ht2)
      (continuous_conv0_left hJ_cont (continuous_chebScaledBasis α49 2)) (fun τ hτ => ?_)
    rw [conv0_chebScaledBasis_two hJ_cont α49_pos hτ]
    push_cast; ring
  have hall : AllColsValid 88 J 0
      ((padTakeZ nRows col0).map (· / sh) ::
       (padTakeZ nRows col1).map (· / sh) ::
       (padTakeZ nRows (chebAddZ col0 (polyIntZ 4 1 col1))).map (· / sh) ::
       (buildColsRec sh padSh nRows (nCols - 3) 0 (col0, e0) (col1, e1)
         (chebAddZ col0 (polyIntZ 4 1 col1), e0 + (8 * e1 + 3 * col1.length))).1)
      (shiftDownErr e0 padSh col0 ((padTakeZ nRows col0).map (· / sh)) ::
       shiftDownErr e1 padSh col1 ((padTakeZ nRows col1).map (· / sh)) ::
       shiftDownErr (e0 + (8 * e1 + 3 * col1.length)) padSh (chebAddZ col0 (polyIntZ 4 1 col1))
         ((padTakeZ nRows (chebAddZ col0 (polyIntZ 4 1 col1))).map (· / sh)) ::
       (buildColsRec sh padSh nRows (nCols - 3) 0 (col0, e0) (col1, e1)
         (chebAddZ col0 (polyIntZ 4 1 col1), e0 + (8 * e1 + 3 * col1.length))).2) :=
    ⟨hcol0.shiftDown α49_pos 88 padSh _,
     hcol1.shiftDown α49_pos 88 padSh _,
     hcol2.shiftDown α49_pos 88 padSh _,
     buildColsRec_valid j88 padSh nRows (nCols - 3) 0 col0 e0 col1 e1 _ _ hcol0 hcol1 hcol2⟩
  exact allColsValid_take 88 J nCols 0 _ _ hall

def linCombCols : List ℤ → List (List ℤ) → List ℤ
  | [], _ => []
  | _, [] => []
  | c :: cs, col :: cols => chebAddZ (chebScaleZ c col) (linCombCols cs cols)

def linCombErr : List ℤ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, e :: es => c.natAbs * e + linCombErr cs es

private lemma inChebTube_linCombCols {S : ℕ} {J : ℝ → ℝ} (hJ : Continuous J) :
    ∀ (cP : List ℤ) (k : ℕ) (cols : List (List ℤ)) (es : List ℕ),
      cP.length ≤ cols.length →
      AllColsValid S J k cols es →
      InChebTube (S + S) α49 (linCombCols cP cols) (linCombErr cP es)
        (conv0 J (fun x => ((2 : ℝ)⁻¹ ^ S) * evalChebAux k cP (2 * (x / α49) - 1)))
  | [], k, _, _, _, _ => by
      simp only [linCombCols, linCombErr, evalChebAux, mul_zero]
      have h0 : conv0 J (fun _ => (0 : ℝ)) = fun _ => 0 := by ext τ; simp [conv0]
      rw [h0]
      exact ⟨continuous_const, fun x _ => by simp [evalChebScaled, evalChebZ, evalChebAux]⟩
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _, _ :: _, [], _, hval => nomatch hval
  | c :: cs, k, col :: cols, e :: es, hlen, ⟨hcol, hrest⟩ => by
      simp only [List.length_cons] at hlen
      have hih := inChebTube_linCombCols hJ cs (k + 1) cols es (by omega) hrest
      have hcol_sc : InChebTube (S + S) α49 (chebScaleZ c col) (c.natAbs * e)
          (fun τ => ((2 : ℝ)⁻¹ ^ S) * ((c : ℝ) * conv0 J (chebScaledBasis α49 k) τ)) := by
        have h1 := hcol.scale_int c
        refine ⟨continuous_const.mul h1.1, fun x hx => ?_⟩
        have heq : evalChebScaled (S + S) α49 (chebScaleZ c col) x =
            ((2 : ℝ)⁻¹ ^ S) * evalChebScaled S α49 (chebScaleZ c col) x := by
          unfold evalChebScaled; rw [pow_add]; ring
        rw [heq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S), pow_add]
        calc ((2 : ℝ)⁻¹ ^ S) * |(c : ℝ) * conv0 J (chebScaledBasis α49 k) x -
                evalChebScaled S α49 (chebScaleZ c col) x|
            ≤ ((2 : ℝ)⁻¹ ^ S) * (((c.natAbs * e : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S)) :=
              mul_le_mul_of_nonneg_left (h1.2 x hx) (by positivity)
          _ = ((c.natAbs * e : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ S) := by ring
      have hcomb := hcol_sc.add hih
      simp only [linCombCols, linCombErr]
      refine ⟨?_, fun τ hτ => ?_⟩
      · exact continuous_conv0_left hJ (continuous_const.mul
          ((continuous_evalChebAux k (c :: cs)).comp
            ((continuous_const.mul (continuous_id.div_const α49)).sub continuous_const)))
      · have hfn : conv0 J (fun x => ((2 : ℝ)⁻¹ ^ S) * evalChebAux k (c :: cs) (2 * (x / α49) - 1)) τ =
            ((2 : ℝ)⁻¹ ^ S) * ((c : ℝ) * conv0 J (chebScaledBasis α49 k) τ) +
              conv0 J (fun x => ((2 : ℝ)⁻¹ ^ S) * evalChebAux (k + 1) cs (2 * (x / α49) - 1)) τ := by
          have hlin : Continuous (fun x : ℝ => 2 * (x / α49) - 1) :=
            (continuous_const.mul (continuous_id.div_const α49)).sub continuous_const
          have heq_f : (fun x => ((2 : ℝ)⁻¹ ^ S) * evalChebAux k (c :: cs) (2 * (x / α49) - 1)) =
              fun x => (((2 : ℝ)⁻¹ ^ S) * (c : ℝ)) * chebScaledBasis α49 k x +
                ((2 : ℝ)⁻¹ ^ S) * evalChebAux (k + 1) cs (2 * (x / α49) - 1) := by
            ext x; simp [evalChebAux, chebScaledBasis]; ring
          have hg1 : Continuous (fun x => (((2 : ℝ)⁻¹ ^ S) * (c : ℝ)) * chebScaledBasis α49 k x) :=
            continuous_const.mul (continuous_chebScaledBasis α49 k)
          have hg2 : Continuous (fun x => ((2 : ℝ)⁻¹ ^ S) * evalChebAux (k + 1) cs (2 * (x / α49) - 1)) :=
            continuous_const.mul ((continuous_evalChebAux (k + 1) cs).comp hlin)
          rw [heq_f, conv0_add_right hJ hg1 hg2, conv0_const_mul_right]
          ring
        rw [hfn]
        exact hcomb.2 τ hτ

attribute [irreducible] ceilDivNat

def optBind {α β : Type} (x : Option α) (d : β) (f : α → β) : β :=
  match x with
  | some a => f a
  | none => d

@[simp] lemma optBind_some {α β : Type} (a : α) (d : β) (f : α → β) :
    optBind (some a) d f = f a := rfl

def applyRectConv (eJ l1J : ℕ) (mat : List (List ℤ) × List ℕ)
    (cPFull : List ℤ) (ePFull : ℕ) : List ℤ × ℕ :=
  let nCols := mat.1.length
  let cP := cPFull.take nCols
  let sh88 := twoPowZ 88
  let p88 := fastPow2 88
  let eP := shiftDownErr ePFull 0 cPFull cP
  let supP := chebL1Nat cP + eP
  let errJ := ceilDivNat (132 * eJ * supP) (125 * p88)
  let l1Jp := l1J + ceilDivNat (132 * eJ) 125
  let errPt := ceilDivNat (eP * l1Jp) p88
  let combHi := linCombCols cP mat.1
  let ecombHi := linCombErr cP mat.2
  let cOut := combHi.map (· / sh88)
  let eOut := errJ + errPt + shiftDownErr ecombHi 88 combHi cOut
  (cOut, eOut)

theorem inChebTube_applyRectConv {J P : ℝ → ℝ} {j88 cPFull : List ℤ} {eJ l1J ePFull : ℕ}
    {mat : List (List ℤ) × List ℕ}
    (hJ : InChebTube 88 α49 j88 eJ J)
    (hl1J : (∫ u in (0 : ℝ)..α49, |J u|) ≤ (l1J : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
    (hmat : AllColsValid 88 (evalChebScaled 88 α49 j88) 0 mat.1 mat.2)
    (hP : InChebTube 88 α49 cPFull ePFull P) :
    let res := applyRectConv eJ l1J mat cPFull ePFull
    InChebTube 88 α49 res.1 res.2 (conv0 J P) := by
  dsimp only [applyRectConv]
  set nCols := mat.1.length
  set cP := cPFull.take nCols
  set eP := shiftDownErr ePFull 0 cPFull cP
  have hP_tr : InChebTube 88 α49 cP eP P := hP.shiftDown α49_pos 88 0 cP
  set Jp := evalChebScaled 88 α49 j88
  have hJp_cont : Continuous Jp := continuous_evalChebScaled 88 α49 j88
  set Pp := evalChebScaled 88 α49 cP
  have hPp_cont : Continuous Pp := continuous_evalChebScaled 88 α49 cP
  have hcP_len : cP.length ≤ mat.1.length := List.length_take_le nCols cPFull
  have hcomb_hi := inChebTube_linCombCols hJp_cont cP 0 mat.1 mat.2 hcP_len hmat
  set combHi := linCombCols cP mat.1
  set ecombHi := linCombErr cP mat.2
  set cOut := combHi.map (· / twoPowZ 88)
  have hcomb_lo : InChebTube 88 α49 cOut (shiftDownErr ecombHi 88 combHi cOut) (conv0 Jp Pp) :=
    hcomb_hi.shiftDown α49_pos 88 88 cOut
  refine ⟨continuous_conv0_left hJ.1 hP.1, fun τ hτ => ?_⟩
  have hsplit_conv : conv0 J P τ =
      conv0 (fun u => J u - Jp u) P τ + (conv0 Jp (fun u => P u - Pp u) τ + conv0 Jp Pp τ) := by
    have h1 : J = fun u => (J u - Jp u) + Jp u := by ext u; ring
    have h2 : P = fun u => (P u - Pp u) + Pp u := by ext u; ring
    have hdJ : Continuous (fun u => J u - Jp u) := hJ.1.sub hJp_cont
    have hdP : Continuous (fun u => P u - Pp u) := hP.1.sub hPp_cont
    conv_lhs => rw [h1]
    rw [conv0_add_left hdJ hJp_cont hP.1]
    congr 1
    conv_lhs => rw [h2]
    exact conv0_add_right hJp_cont hdP hPp_cont τ
  have hb1 : |conv0 (fun u => J u - Jp u) P τ| ≤
      (ceilDivNat (132 * eJ * (chebL1Nat cP + eP)) (125 * fastPow2 88) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    rw [conv0_comm]
    have hsupP : ∀ x ∈ Icc 0 α49, |P x| ≤ ((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
      fun x hx => hP_tr.sup_le α49_pos hx
    have hl1_diff : (∫ u in (0 : ℝ)..α49, |J u - Jp u|) ≤
        α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
      calc (∫ u in (0 : ℝ)..α49, |J u - Jp u|)
          ≤ ∫ _ in (0 : ℝ)..α49, ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            intervalIntegral.integral_mono_on α49_pos.le
              ((hJ.1.sub hJp_cont).abs.intervalIntegrable 0 α49)
              intervalIntegrable_const
              (fun u hu => hJ.2 u hu)
        _ = α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hy := abs_conv0_le_sup_mul_l1 hP.1 (hJ.1.sub hJp_cont) (by positivity : (0 : ℝ) ≤ ((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) hsupP hτ.1 hτ.2
    refine hy.trans ?_
    have hmul_le : (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
        (∫ u in (0 : ℝ)..α49, |J u - Jp u|) ≤
        (((132 * eJ * (chebL1Nat cP + eP) : ℕ) : ℝ) / ((125 * fastPow2 88 : ℕ) : ℝ)) *
          ((2 : ℝ)⁻¹ ^ 88) := by
      calc (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
              (∫ u in (0 : ℝ)..α49, |J u - Jp u|)
          ≤ (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
              (α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88))) :=
            mul_le_mul_of_nonneg_left hl1_diff (by positivity)
        _ = (((132 * eJ * (chebL1Nat cP + eP) : ℕ) : ℝ) / ((125 * fastPow2 88 : ℕ) : ℝ)) *
              ((2 : ℝ)⁻¹ ^ 88) := by
            unfold α49; rw [fastPow2_eq]
            push_cast
            have h2 : ((2 : ℝ)⁻¹ ^ 88) = 1 / ((2 : ℝ) ^ 88) := by rw [inv_pow, one_div]
            rw [h2]; ring
    exact hmul_le.trans (mul_le_mul_of_nonneg_right
      (le_ceilDivNat (by rw [fastPow2_eq]; exact Nat.mul_pos (by norm_num) (pow_pos (by norm_num) 88))) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88))
  have hb2 : |conv0 Jp (fun u => P u - Pp u) τ| ≤
      (ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (fastPow2 88) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    rw [conv0_comm]
    have hl1_Jp : (∫ u in (0 : ℝ)..α49, |Jp u|) ≤
        ((l1J + ceilDivNat (132 * eJ) 125 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      have hpt_le : ∀ u ∈ Icc 0 α49, |Jp u| ≤ |J u| + (eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        intro u hu
        have : Jp u = J u - (J u - Jp u) := by ring
        conv_lhs => rw [this]
        exact (abs_sub _ _).trans (add_le_add le_rfl (hJ.2 u hu))
      have hint_sum : (∫ u in (0 : ℝ)..α49, |Jp u|) ≤
          (∫ u in (0 : ℝ)..α49, |J u|) + α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
        calc (∫ u in (0 : ℝ)..α49, |Jp u|)
            ≤ ∫ u in (0 : ℝ)..α49, (|J u| + (eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
              intervalIntegral.integral_mono_on α49_pos.le
                (hJp_cont.abs.intervalIntegrable 0 α49)
                ((hJ.1.abs.intervalIntegrable 0 α49).add intervalIntegrable_const)
                hpt_le
          _ = (∫ u in (0 : ℝ)..α49, |J u|) + α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
              rw [intervalIntegral.integral_add (hJ.1.abs.intervalIntegrable 0 α49)
                intervalIntegrable_const]
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hα_ceil : α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ≤
          (ceilDivNat (132 * eJ) 125 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        have heq : α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) =
            (((132 * eJ : ℕ) : ℝ) / (125 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
          unfold α49; push_cast; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (le_ceilDivNat (by norm_num)) (by positivity)
      rw [Nat.cast_add, add_mul]
      exact hint_sum.trans (add_le_add hl1J hα_ceil)
    have hy := abs_conv0_le_sup_mul_l1 (hP.1.sub hPp_cont) hJp_cont
      (by positivity : (0 : ℝ) ≤ (eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) (fun x hx => hP_tr.2 x hx) hτ.1 hτ.2
    refine hy.trans ?_
    have hmul_le : ((eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) * (∫ u in (0 : ℝ)..α49, |Jp u|) ≤
        (((eP * (l1J + ceilDivNat (132 * eJ) 125) : ℕ) : ℝ) / ((fastPow2 88 : ℕ) : ℝ)) *
          ((2 : ℝ)⁻¹ ^ 88) := by
      calc ((eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) * (∫ u in (0 : ℝ)..α49, |Jp u|)
          ≤ ((eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
              (((l1J + ceilDivNat (132 * eJ) 125 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            mul_le_mul_of_nonneg_left hl1_Jp (by positivity)
        _ = (((eP * (l1J + ceilDivNat (132 * eJ) 125) : ℕ) : ℝ) / ((fastPow2 88 : ℕ) : ℝ)) *
              ((2 : ℝ)⁻¹ ^ 88) := by
            rw [fastPow2_eq]; push_cast
            have h2 : ((2 : ℝ)⁻¹ ^ 88) = 1 / ((2 : ℝ) ^ 88) := by rw [inv_pow, one_div]
            rw [h2]; ring
    exact hmul_le.trans (mul_le_mul_of_nonneg_right
      (le_ceilDivNat (by rw [fastPow2_eq]; exact pow_pos (by norm_num) 88)) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88))
  rw [hsplit_conv]
  have htri : |(conv0 (fun u => J u - Jp u) P τ +
      (conv0 Jp (fun u => P u - Pp u) τ + conv0 Jp Pp τ)) - evalChebScaled 88 α49 cOut τ| ≤
      |conv0 (fun u => J u - Jp u) P τ| +
        (|conv0 Jp (fun u => P u - Pp u) τ| + |conv0 Jp Pp τ - evalChebScaled 88 α49 cOut τ|) := by
    have : (conv0 (fun u => J u - Jp u) P τ +
        (conv0 Jp (fun u => P u - Pp u) τ + conv0 Jp Pp τ)) - evalChebScaled 88 α49 cOut τ =
      conv0 (fun u => J u - Jp u) P τ +
        (conv0 Jp (fun u => P u - Pp u) τ + (conv0 Jp Pp τ - evalChebScaled 88 α49 cOut τ)) := by ring
    conv_lhs => rw [this]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  have hgoal_rhs :
      ((ceilDivNat (132 * eJ * (chebL1Nat cP + eP)) (125 * fastPow2 88) +
        ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (fastPow2 88) +
        shiftDownErr ecombHi 88 combHi cOut : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) =
      (ceilDivNat (132 * eJ * (chebL1Nat cP + eP)) (125 * fastPow2 88) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) +
        ((ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (fastPow2 88) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) +
          (shiftDownErr ecombHi 88 combHi cOut : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
    rw [Nat.cast_add, Nat.cast_add]; ring
  rw [hgoal_rhs]
  exact htri.trans (add_le_add hb1 (add_le_add hb2 (hcomb_lo.2 τ hτ)))

/-! ## Section 4b: GMP `Nat`-Packed Fast Matrix-Vector Multiply (`linCombColsFast`) -/

def forceOptNatList (x : Option (List ℕ)) : Option (Option (List ℕ)) :=
  match x with
  | none => some none
  | some ns =>
      match forceNatListOpt ns with
      | some v => some (some v)
      | none => none

@[simp] lemma forceOptNatList_eq (x : Option (List ℕ)) : forceOptNatList x = some x := by
  cases x <;> simp [forceOptNatList]

def forceAccOpt (t : ℕ × ℕ × ℤ) : Option (ℕ × ℕ × ℤ) :=
  optBind (forceNatOpt t.1) none fun sp =>
  optBind (forceNatOpt t.2.1) none fun sn =>
  optBind (forceIntOpt t.2.2) none fun cs =>
  some (sp, sn, cs)

@[simp] lemma forceAccOpt_eq (t : ℕ × ℕ × ℤ) : forceAccOpt t = some t := by
  rcases t with ⟨sp, sn, cs⟩
  simp [forceAccOpt]

def packNatVec (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => u + B * packNatVec B us

private lemma add_mul_div_mod_of_lt {u B P : ℕ} (hu : u < B) :
    (u + B * P) / B = P ∧ (u + B * P) % B = u := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hdm := Nat.div_add_mod (u + B * P) B
  have hlt := Nat.mod_lt (u + B * P) hB
  set q := (u + B * P) / B
  set r := (u + B * P) % B
  rcases lt_trichotomy q P with hq | hq | hq
  · have h1 : B * (q + 1) ≤ B * P := Nat.mul_le_mul_left B hq
    rw [Nat.mul_add, Nat.mul_one] at h1; omega
  · refine ⟨hq, ?_⟩; linarith [hdm, congrArg (B * ·) hq]
  · have h1 : B * (P + 1) ≤ B * q := Nat.mul_le_mul_left B hq
    rw [Nat.mul_add, Nat.mul_one] at h1; omega

def shiftColNat (O : ℕ) : List ℤ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
      if x + (O : ℤ) < 0 then none
      else if 2 * O ≤ (x + (O : ℤ)).toNat then none
      else
        match shiftColNat O xs with
        | some us => some ((x + (O : ℤ)).toNat :: us)
        | none => none

def packColsAux (O B R : ℕ) : List (List ℤ) → Option (List ℕ)
  | [] => some []
  | col :: cols =>
      if col.length == R then
        optBind (shiftColNat O col) none fun us =>
        optBind (packColsAux O B R cols) none fun rest =>
        optBind (forceNatOpt (packNatVec B us)) none fun p =>
        some (p :: rest)
      else none

def dotPackedPosNeg : List ℤ → List ℕ → (ℕ × ℕ × ℤ)
  | [], _ => (0, 0, 0)
  | _, [] => (0, 0, 0)
  | c :: cs, p :: ps =>
      let cp : ℕ := if 0 ≤ c then c.toNat else 0
      let cn : ℕ := if c < 0 then (-c).toNat else 0
      optBind (forceAccOpt (dotPackedPosNeg cs ps)) (0, 0, 0) fun acc =>
      optBind (forceNatOpt (cp * p + acc.1)) (0, 0, 0) fun sp' =>
      optBind (forceNatOpt (cn * p + acc.2.1)) (0, 0, 0) fun sn' =>
      optBind (forceIntOpt (c + acc.2.2)) (0, 0, 0) fun cs' =>
      (sp', sn', cs')

def unpackSub (cSum : ℤ) (O B : ℕ) : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | r + 1, sp, sn =>
      optBind (forceIntOpt (((sp % B : ℕ) : ℤ) - ((sn % B : ℕ) : ℤ) - cSum * (O : ℤ))) [] fun v =>
      optBind (forceNatOpt (sp / B)) [] fun qp =>
      optBind (forceNatOpt (sn / B)) [] fun qn =>
      v :: unpackSub cSum O B r qp qn

def linCombColsFast (O B R : ℕ) (pcolsOpt : Option (List ℕ))
    (cols : List (List ℤ)) (cP : List ℤ) : List ℤ :=
  match cP with
  | [] => []
  | _ :: _ =>
      match pcolsOpt with
      | some pcols =>
          if 0 < O ∧ cP.length ≤ cols.length ∧ (chebL1Nat cP + 1) * (2 * O) ≤ B then
            match forceAccOpt (dotPackedPosNeg cP pcols) with
            | some acc => unpackSub acc.2.2 O B R acc.1 acc.2.1
            | none => linCombCols cP cols
          else linCombCols cP cols
      | none => linCombCols cP cols

private def ColSpec (O : ℕ) : List ℤ → List ℕ → Prop
  | [], [] => True
  | x :: xs, u :: us => (u : ℤ) = x + (O : ℤ) ∧ u < 2 * O ∧ ColSpec O xs us
  | _, _ => False

private lemma colSpec_len_and_lt {O : ℕ} :
    ∀ {col : List ℤ} {us : List ℕ},
      ColSpec O col us → col.length = us.length ∧ ∀ u ∈ us, u < 2 * O
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: xs, u :: us, ⟨_, hu_lt, htl⟩ => by
      obtain ⟨hlen, hbd⟩ := colSpec_len_and_lt htl
      refine ⟨by simp [hlen], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hu_lt
      · exact hbd w hw'

private lemma shiftColNat_spec (O : ℕ) :
    ∀ (col : List ℤ) (us : List ℕ),
      shiftColNat O col = some us → us.length = col.length ∧ ColSpec O col us
  | [], us, h => by
      simp only [shiftColNat, Option.some.injEq] at h
      subst h; exact ⟨rfl, trivial⟩
  | x :: xs, us, h => by
      unfold shiftColNat at h
      by_cases hneg : x + (O : ℤ) < 0
      · simp [hneg] at h
      · by_cases hge : 2 * O ≤ (x + (O : ℤ)).toNat
        · simp [hneg, hge] at h
        · simp only [hneg, hge, ↓reduceIte] at h
          rcases hrec : shiftColNat O xs with _ | us' <;> rw [hrec] at h
          · simp at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hlen, hsp⟩ := shiftColNat_spec O xs us' hrec
            have hnn : 0 ≤ x + (O : ℤ) := not_lt.mp hneg
            have hlt : (x + (O : ℤ)).toNat < 2 * O := not_le.mp hge
            exact ⟨by simp [hlen], Int.toNat_of_nonneg hnn, hlt, hsp⟩

private def ColsPackedSpec (O B R : ℕ) : List (List ℤ) → List ℕ → Prop
  | [], [] => True
  | col :: cols, p :: ps =>
      (∃ us : List ℕ, us.length = R ∧ ColSpec O col us ∧ p = packNatVec B us) ∧
        ColsPackedSpec O B R cols ps
  | _, _ => False

private lemma packColsAux_spec (O B R : ℕ) :
    ∀ (cols : List (List ℤ)) (pcols : List ℕ),
      packColsAux O B R cols = some pcols → ColsPackedSpec O B R cols pcols
  | [], pcols, h => by
      simp only [packColsAux, Option.some.injEq] at h
      subst h; trivial
  | col :: cols, pcols, h => by
      unfold packColsAux at h
      by_cases hlenB : (col.length == R) = true
      · simp only [hlenB, ↓reduceIte] at h
        have hlen : col.length = R := beq_iff_eq.mp hlenB
        rcases hs : shiftColNat O col with _ | us <;> rw [hs] at h
        · simp [optBind] at h
        · rcases hp : packColsAux O B R cols with _ | rest <;> rw [hp] at h
          · simp [optBind] at h
          · simp only [optBind, forceNatOpt_eq, Option.some.injEq] at h
            subst h
            obtain ⟨hus_len, hus_sp⟩ := shiftColNat_spec O col us hs
            exact ⟨⟨us, hus_len.trans hlen, hus_sp, rfl⟩, packColsAux_spec O B R cols rest hp⟩
      · simp [hlenB] at h

private def vecOfLinComb (R : ℕ) (cP : List ℤ) (cols : List (List ℤ)) : List ℤ :=
  match cP with
  | [] => List.replicate R 0
  | _ :: _ => linCombCols cP cols

private lemma chebAddZ_replicate_zero_right :
    ∀ (xs : List ℤ), chebAddZ xs (List.replicate xs.length 0) = xs
  | [] => rfl
  | x :: xs => by
      simp [List.replicate_succ, chebAddZ, chebAddZ_replicate_zero_right xs]

private lemma vecOfLinComb_cons (R : ℕ) (c : ℤ) (cs : List ℤ) (col : List ℤ) (cols : List (List ℤ))
    (hcol_len : col.length = R) :
    vecOfLinComb R (c :: cs) (col :: cols) =
      chebAddZ (chebScaleZ c col) (vecOfLinComb R cs cols) := by
  cases cs with
  | nil =>
      simp only [vecOfLinComb, linCombCols]
      have hsc_len : (chebScaleZ c col).length = R := by
        rw [← hcol_len]
        clear hcol_len
        induction col with
        | nil => rfl
        | cons _ tl ih => simp [chebScaleZ, ih]
      rw [← hsc_len, chebAddZ_replicate_zero_right]
      cases chebScaleZ c col <;> rfl
  | cons _ _ => rfl

private def UnpackVecSpec (O : ℕ) (csum : ℤ) : List ℕ → List ℕ → List ℤ → Prop
  | [], [], [] => True
  | up :: ups, un :: uns, z :: zs =>
      z = (up : ℤ) - (un : ℤ) - csum * (O : ℤ) ∧ UnpackVecSpec O csum ups uns zs
  | _, _, _ => False

private lemma unpackVecSpec_replicate_zero (O : ℕ) :
    ∀ R : ℕ, UnpackVecSpec O 0 (List.replicate R 0) (List.replicate R 0) (List.replicate R 0)
  | 0 => trivial
  | r + 1 => ⟨by norm_num, unpackVecSpec_replicate_zero O r⟩

private lemma packNatVec_replicate_zero (B : ℕ) :
    ∀ R : ℕ, packNatVec B (List.replicate R 0) = 0
  | 0 => rfl
  | r + 1 => by simp [List.replicate_succ, packNatVec, packNatVec_replicate_zero B r]

private lemma packNatVec_step (B cp : ℕ) :
    ∀ (us ups : List ℕ), us.length = ups.length →
      cp * packNatVec B us + packNatVec B ups =
        packNatVec B (List.zipWith (fun u up => cp * u + up) us ups)
  | [], [], _ => by simp [packNatVec]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | u :: us, up :: ups, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, packNatVec, ← packNatVec_step B cp us ups h]
      ring

private lemma zipWith_lin_bound (a M1 M2 : ℕ) :
    ∀ (xs ys : List ℕ),
      (∀ x ∈ xs, x < M1) → (∀ y ∈ ys, y ≤ M2) →
      ∀ w ∈ List.zipWith (fun x y => a * x + y) xs ys, w ≤ a * M1 + M2
  | [], _, _, _ => by simp
  | _, [], _, _ => by simp
  | x :: xs, y :: ys, hx, hy => by
      intro w hw
      simp only [List.zipWith_cons_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Nat.add_le_add
          (Nat.mul_le_mul_left a (Nat.le_of_lt (hx x (by simp))))
          (hy y (by simp))
      · exact zipWith_lin_bound a M1 M2 xs ys
          (fun x' hx' => hx x' (by simp [hx']))
          (fun y' hy' => hy y' (by simp [hy'])) w hw'

private lemma unpackVecSpec_step (O : ℕ) (c csum : ℤ) (cp cn : ℕ)
    (hcp_cn : (cp : ℤ) - (cn : ℤ) = c) :
    ∀ (col : List ℤ) {zs : List ℤ} {us ups uns : List ℕ},
      us.length = ups.length →
      ColSpec O col us →
      UnpackVecSpec O csum ups uns zs →
      UnpackVecSpec O (c + csum)
        (List.zipWith (fun u up => cp * u + up) us ups)
        (List.zipWith (fun u un => cn * u + un) us uns)
        (chebAddZ (chebScaleZ c col) zs)
  | [], zs, us, ups, uns, hlen, h1, h2 => by
      cases us with
      | nil =>
          cases ups with
          | nil =>
              cases uns with
              | nil =>
                  cases zs with
                  | nil => trivial
                  | cons _ _ => exact False.elim h2
              | cons _ _ => cases zs <;> exact False.elim h2
          | cons _ _ =>
              cases uns with
              | nil => cases zs <;> exact False.elim h2
              | cons _ _ =>
                  cases zs with
                  | nil => exact False.elim h2
                  | cons _ _ => simp at hlen
      | cons _ _ => exact False.elim h1
  | x :: xs, zs, us, ups, uns, hlen, h1, h2 => by
      cases us with
      | nil => exact False.elim h1
      | cons u us =>
          rcases h1 with ⟨hu_eq, _, hcol_tl⟩
          cases ups with
          | nil =>
              cases uns with
              | nil =>
                  cases zs with
                  | nil => simp at hlen
                  | cons _ _ => exact False.elim h2
              | cons _ _ => cases zs <;> exact False.elim h2
          | cons up ups =>
              cases uns with
              | nil => cases zs <;> exact False.elim h2
              | cons un uns =>
                  cases zs with
                  | nil => exact False.elim h2
                  | cons z zs =>
                      rcases h2 with ⟨hz_eq, hsp_tl⟩
                      dsimp only [List.zipWith_cons_cons, chebScaleZ, chebAddZ, UnpackVecSpec]
                      refine ⟨?_, unpackVecSpec_step O c csum cp cn hcp_cn xs (by simp at hlen; exact hlen) hcol_tl hsp_tl⟩
                      have hx : x = (u : ℤ) - (O : ℤ) := by linarith
                      rw [← hcp_cn, hx, hz_eq]
                      push_cast; ring

private lemma dotPackedPosNeg_spec (O B R : ℕ) :
    ∀ (cP : List ℤ) (cols : List (List ℤ)) (pcols : List ℕ),
      cP.length ≤ cols.length →
      ColsPackedSpec O B R cols pcols →
      let acc := dotPackedPosNeg cP pcols
      acc.2.2 = cP.sum ∧
        ∃ (ups uns : List ℕ),
          ups.length = R ∧ uns.length = R ∧
          acc.1 = packNatVec B ups ∧ acc.2.1 = packNatVec B uns ∧
          (∀ u ∈ ups, u ≤ chebL1Nat cP * (2 * O)) ∧
          (∀ u ∈ uns, u ≤ chebL1Nat cP * (2 * O)) ∧
          UnpackVecSpec O cP.sum ups uns (vecOfLinComb R cP cols)
  | [], _, _, _, _ => by
      dsimp only [dotPackedPosNeg]
      refine ⟨by simp, List.replicate R 0, List.replicate R 0,
        by simp, by simp,
        (packNatVec_replicate_zero B R).symm, (packNatVec_replicate_zero B R).symm,
        ?_, ?_, by simpa [vecOfLinComb] using unpackVecSpec_replicate_zero O R⟩
      · intro u hu; rw [(List.mem_replicate.mp hu).2]; exact Nat.zero_le _
      · intro u hu; rw [(List.mem_replicate.mp hu).2]; exact Nat.zero_le _
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, hsp => nomatch hsp
  | c :: cs, col :: cols, p :: ps, hlen, ⟨⟨us, hus_len, hus_col, hp_eq⟩, htail_sp⟩ => by
      simp only [List.length_cons] at hlen
      obtain ⟨hcsum, ups, uns, hups_len, huns_len, hacc1, hacc2, hups_bd, huns_bd, hunp⟩ :=
        dotPackedPosNeg_spec O B R cs cols ps (by omega) htail_sp
      obtain ⟨hcol_us_len, hus_lt⟩ := colSpec_len_and_lt hus_col
      have hcol_len : col.length = R := hcol_us_len.trans hus_len
      dsimp only [dotPackedPosNeg]
      simp only [forceAccOpt_eq, forceNatOpt_eq, forceIntOpt_eq, optBind_some, List.sum_cons, chebL1Nat]
      set cp : ℕ := if 0 ≤ c then c.toNat else 0
      set cn : ℕ := if c < 0 then (-c).toNat else 0
      have hcp_cn : (cp : ℤ) - (cn : ℤ) = c := by
        dsimp only [cp, cn]; split_ifs <;> omega
      have hcp_le : cp ≤ c.natAbs := by dsimp only [cp]; split_ifs <;> omega
      have hcn_le : cn ≤ c.natAbs := by dsimp only [cn]; split_ifs <;> omega
      refine ⟨by rw [hcsum],
        List.zipWith (fun u up => cp * u + up) us ups,
        List.zipWith (fun u un => cn * u + un) us uns,
        by simp [hus_len, hups_len], by simp [hus_len, huns_len],
        by rw [hp_eq, hacc1, packNatVec_step B cp us ups (hus_len.trans hups_len.symm)],
        by rw [hp_eq, hacc2, packNatVec_step B cn us uns (hus_len.trans huns_len.symm)],
        ?_, ?_, ?_⟩
      · intro w hw
        have hw1 := zipWith_lin_bound cp (2 * O) (chebL1Nat cs * (2 * O)) us ups hus_lt hups_bd w hw
        have hw2 : cp * (2 * O) + chebL1Nat cs * (2 * O) ≤ (c.natAbs + chebL1Nat cs) * (2 * O) := by
          rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right (2 * O) hcp_le) _
        exact hw1.trans hw2
      · intro w hw
        have hw1 := zipWith_lin_bound cn (2 * O) (chebL1Nat cs * (2 * O)) us uns hus_lt huns_bd w hw
        have hw2 : cn * (2 * O) + chebL1Nat cs * (2 * O) ≤ (c.natAbs + chebL1Nat cs) * (2 * O) := by
          rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right (2 * O) hcn_le) _
        exact hw1.trans hw2
      · rw [vecOfLinComb_cons R c cs col cols hcol_len]
        exact unpackVecSpec_step O c cs.sum cp cn hcp_cn col (hus_len.trans hups_len.symm) hus_col hunp

private lemma unpackSub_spec (cSum : ℤ) (O B : ℕ) :
    ∀ (R : ℕ) (ups uns : List ℕ) (zs : List ℤ),
      ups.length = R → uns.length = R →
      (∀ u ∈ ups, u < B) → (∀ u ∈ uns, u < B) →
      UnpackVecSpec O cSum ups uns zs →
      unpackSub cSum O B R (packNatVec B ups) (packNatVec B uns) = zs
  | 0, [], [], [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, _, h, _, _, _, _ => by simp at h
  | 0, [], _ :: _, _, _, h, _, _, _ => by simp at h
  | 0, [], [], _ :: _, _, _, _, _, hsp => nomatch hsp
  | r + 1, [], _, _, h, _, _, _, _ => by simp at h
  | r + 1, _ :: _, [], _, _, h, _, _, _ => by simp at h
  | r + 1, _ :: _, _ :: _, [], _, _, _, _, hsp => nomatch hsp
  | r + 1, up :: ups, un :: uns, z :: zs, hlen1, hlen2, hbd1, hbd2, ⟨hz, htl⟩ => by
      have hup_lt : up < B := hbd1 up (by simp)
      have hun_lt : un < B := hbd2 un (by simp)
      obtain ⟨hdiv1, hmod1⟩ := add_mul_div_mod_of_lt hup_lt
      obtain ⟨hdiv2, hmod2⟩ := add_mul_div_mod_of_lt hun_lt
      simp only [packNatVec, unpackSub, forceIntOpt_eq, forceNatOpt_eq, optBind_some]
      rw [hmod1, hmod2, hdiv1, hdiv2]
      rw [← hz, unpackSub_spec cSum O B r ups uns zs
        (by simp at hlen1; exact hlen1) (by simp at hlen2; exact hlen2)
        (fun u hu => hbd1 u (by simp [hu]))
        (fun u hu => hbd2 u (by simp [hu])) htl]

theorem linCombColsFast_eq (O B R : ℕ) (cols : List (List ℤ)) (cP : List ℤ) :
    linCombColsFast O B R (packColsAux O B R cols) cols cP = linCombCols cP cols := by
  cases cP with
  | nil => rfl
  | cons c cs =>
      unfold linCombColsFast
      rcases hp : packColsAux O B R cols with _ | pcols
      · rfl
      · split_ifs with hcond
        · rcases hcond with ⟨hO, hlen, hB_le⟩
          simp only [forceAccOpt_eq]
          have hpspec := packColsAux_spec O B R cols pcols hp
          obtain ⟨hcsum, ups, uns, hups_len, huns_len, hacc1, hacc2, hups_bd, huns_bd, hunp⟩ :=
            dotPackedPosNeg_spec O B R (c :: cs) cols pcols hlen hpspec
          have hlt_B : chebL1Nat (c :: cs) * (2 * O) < B := by
            have hstep : chebL1Nat (c :: cs) * (2 * O) < (chebL1Nat (c :: cs) + 1) * (2 * O) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le hstep hB_le
          rw [hcsum, hacc1, hacc2]
          exact unpackSub_spec (c :: cs).sum O B R ups uns (linCombCols (c :: cs) cols)
            hups_len huns_len
            (fun u hu => Nat.lt_of_le_of_lt (hups_bd u hu) hlt_B)
            (fun u hu => Nat.lt_of_le_of_lt (huns_bd u hu) hlt_B)
            hunp
        · rfl

def applyRectConvFast (nRows eJ l1J : ℕ) (mat : List (List ℤ) × List ℕ)
    (pcolsOpt : Option (List ℕ)) (cPFull : List ℤ) (ePFull : ℕ) : List ℤ × ℕ :=
  let nCols := mat.1.length
  optBind (forceListOpt (cPFull.take nCols)) ([], 0) fun cP =>
  optBind (forceIntOpt (twoPowZ 88)) ([], 0) fun sh88 =>
  optBind (forceNatOpt (fastPow2 88)) ([], 0) fun p88 =>
  optBind (forceNatOpt (shiftDownErr ePFull 0 cPFull cP)) ([], 0) fun eP =>
  let supP := chebL1Nat cP + eP
  let errJ := ceilDivNat (132 * eJ * supP) (125 * p88)
  let l1Jp := l1J + ceilDivNat (132 * eJ) 125
  let errPt := ceilDivNat (eP * l1Jp) p88
  optBind (forceListOpt (linCombColsFast (fastPow2 100) (fastPow2 240) nRows pcolsOpt mat.1 cP)) ([], 0) fun combHi =>
  optBind (forceNatOpt (linCombErr cP mat.2)) ([], 0) fun ecombHi =>
  optBind (forceListOpt (combHi.map (· / sh88))) ([], 0) fun cOut =>
  optBind (forceNatOpt (errJ + errPt + shiftDownErr ecombHi 88 combHi cOut)) ([], 0) fun eOut =>
  (cOut, eOut)

lemma applyRectConvFast_eq (nRows eJ l1J : ℕ) (mat : List (List ℤ) × List ℕ)
    (cPFull : List ℤ) (ePFull : ℕ) :
    applyRectConvFast nRows eJ l1J mat
      (packColsAux (fastPow2 100) (fastPow2 240) nRows mat.1) cPFull ePFull =
      applyRectConv eJ l1J mat cPFull ePFull := by
  delta applyRectConvFast applyRectConv
  simp only [forceListOpt_eq, forceIntOpt_eq, forceNatOpt_eq, optBind_some, linCombColsFast_eq]

/-! ## Section 5: Certified `siteJ1` Tubes, AM-GM `L¹` Bounds & `W_{43..49}` Checkpoint -/

def extCphis49 (p : Fin 5) : List ℤ :=
  Fin.cases [twoPowZ 54] cphis49 p

lemma evalChebScaled_extCphis49 (p : Fin 5) :
    evalChebScaled 54 α49 (extCphis49 p) = extTagFn φ49 p := by
  refine Fin.cases ?_ (fun _ => rfl) p
  ext x
  unfold extCphis49 extTagFn evalChebScaled evalChebZ evalChebAux
  simp [Fin.cases_zero, chebT, twoPowZ_eq]
  have h2 : ((2 : ℝ)⁻¹ ^ 54) * ((2 : ℝ) ^ 54) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  linarith

lemma evalChebScaled_chebMulZ (S₁ S₂ : ℕ) (γ : ℝ) (as bs : List ℤ) (x : ℝ) :
    evalChebScaled (S₁ + S₂ + 1) γ (chebMulZ as bs) x =
      evalChebScaled S₁ γ as x * evalChebScaled S₂ γ bs x := by
  unfold evalChebScaled
  rw [evalChebZ_chebMulZ, pow_add, pow_add, pow_one]
  ring

def cJ219_49 (p q : Fin 5) : List ℤ :=
  chebMulZ (chebMulZ cg49 cg49) (chebMulZ (extCphis49 p) (extCphis49 q))

def cJ88_49 (p q : Fin 5) : List ℤ :=
  (cJ219_49 p q).map (· / twoPowZ 131)

def eJ88_49 (p q : Fin 5) : ℕ :=
  shiftDownErr 0 131 (cJ219_49 p q) (cJ88_49 p q)

theorem inChebTube_siteJ1_49 (p q : Fin 5) :
    InChebTube 88 α49 (cJ88_49 p q) (eJ88_49 p q) (siteJ1 g49 φ49 p q) := by
  have hexact : evalChebScaled (88 + 131) α49 (cJ219_49 p q) = siteJ1 g49 φ49 p q := by
    ext x
    unfold cJ219_49
    rw [show 88 + 131 = 109 + 109 + 1 from rfl, evalChebScaled_chebMulZ 109 109,
      show (109 : ℕ) = 54 + 54 + 1 from rfl, evalChebScaled_chebMulZ 54 54,
      evalChebScaled_chebMulZ 54 54, evalChebScaled_extCphis49, evalChebScaled_extCphis49]
    unfold siteJ1 g49; ring
  have h219_tube : InChebTube (88 + 131) α49 (cJ219_49 p q) 0 (siteJ1 g49 φ49 p q) := by
    rw [← hexact]; exact InChebTube.of_poly (88 + 131) α49 (cJ219_49 p q)
  exact h219_tube.shiftDown α49_pos 88 131 (cJ88_49 p q)

def diagL2_88_49 (p : Fin 5) : ℕ :=
  let gp109 := chebMulZ cg49 (extCphis49 p)
  let sq219 := chebMulZ gp109 gp109
  let pint := polyIntZ 66 125 sq219
  let ub219 := (max 0 pint.sum).toNat + 3 * sq219.length
  ceilDivNat ub219 (fastPow2 131)

def l1Site88_49 (p q : Fin 5) : ℕ :=
  ceilDivNat (diagL2_88_49 p + diagL2_88_49 q) 2

theorem l1_siteJ1_49_bound (p q : Fin 5) :
    (∫ u in (0 : ℝ)..α49, |siteJ1 g49 φ49 p q u|) ≤
      (l1Site88_49 p q : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  have hdiag : ∀ r : Fin 5,
      (∫ u in (0 : ℝ)..α49, (g49 u * extTagFn φ49 r u) ^ 2) ≤
        (diagL2_88_49 r : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    intro r
    set gp109 := chebMulZ cg49 (extCphis49 r)
    set sq219 := chebMulZ gp109 gp109
    have hsq_eq : (fun u => (g49 u * extTagFn φ49 r u) ^ 2) = evalChebScaled 219 α49 sq219 := by
      ext u
      dsimp [sq219, gp109]
      rw [show (219 : ℕ) = 109 + 109 + 1 from rfl, evalChebScaled_chebMulZ 109 109,
        show (109 : ℕ) = 54 + 54 + 1 from rfl, evalChebScaled_chebMulZ 54 54,
        evalChebScaled_extCphis49]
      unfold g49; ring
    rw [hsq_eq]
    have hub := integral_evalChebScaled_full_le α49_pos 219 sq219 (num := 66) (den := 125)
      (by norm_num) (by unfold α49; norm_num)
    refine hub.trans ?_
    unfold diagL2_88_49
    have hpow : ((2 : ℝ)⁻¹ ^ 219) = (1 / ((fastPow2 131 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
      have h219 : (219 : ℕ) = 131 + 88 := rfl
      rw [h219, pow_add, fastPow2_eq, Nat.cast_pow, Nat.cast_ofNat, inv_pow, one_div]
    rw [hpow, ← mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_right (le_ceilDivNat (by rw [fastPow2_eq]; exact pow_pos (by norm_num) 131)) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88)
  have ham := l1_tagged_site_am_gm (continuous_evalChebScaled 54 α49 cg49)
    (continuous_extTagFn (fun a => continuous_evalChebScaled 54 α49 (cphis49 a)) p)
    (continuous_extTagFn (fun a => continuous_evalChebScaled 54 α49 (cphis49 a)) q) α49_pos.le
  refine ham.trans ?_
  calc ((∫ x in (0 : ℝ)..α49, (g49 x * extTagFn φ49 p x) ^ 2) +
          (∫ x in (0 : ℝ)..α49, (g49 x * extTagFn φ49 q x) ^ 2)) / 2
      ≤ ((diagL2_88_49 p : ℝ) * ((2 : ℝ)⁻¹ ^ 88) +
          (diagL2_88_49 q : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) / 2 := by
        linarith [hdiag p, hdiag q]
    _ = (((diagL2_88_49 p + diagL2_88_49 q : ℕ) : ℝ) / (2 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
        push_cast; ring
    _ ≤ (l1Site88_49 p q : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
        mul_le_mul_of_nonneg_right (le_ceilDivNat (by norm_num)) (by positivity)

def iterW00Fast (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ) (pcolsOpt : Option (List ℕ))
    (eJ00 l1J00 : ℕ) : ℕ → (List ℤ × ℕ) → List (List ℤ × ℕ)
  | 0, _ => []
  | fuel + 1, cur =>
      optBind (forceListOpt (cur.1.take 48)) [] fun c48 =>
      optBind (forceNatOpt (shiftDownErr cur.2 0 cur.1 c48)) [] fun e48 =>
      optBind (forceTubeOpt (applyRectConvFast nRows eJ00 l1J00 mat00 pcolsOpt cur.1 cur.2)) [] fun next =>
      (c48, e48) :: iterW00Fast nRows mat00 pcolsOpt eJ00 l1J00 fuel next

def stepW00NFast (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ) (pcolsOpt : Option (List ℕ))
    (eJ00 l1J00 : ℕ) : ℕ → (List ℤ × ℕ) → (List ℤ × ℕ)
  | 0, cur => cur
  | n + 1, cur =>
      optBind (forceTubeOpt (applyRectConvFast nRows eJ00 l1J00 mat00 pcolsOpt cur.1 cur.2)) ([], 0) fun next =>
      stepW00NFast nRows mat00 pcolsOpt eJ00 l1J00 n next

end TruthMines.UnconditionalPrimeGaps
