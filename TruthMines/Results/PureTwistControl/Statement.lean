module

public import TruthMines.Results.IwasawaRegulatorIndex.Statement

/-!
Closed arithmetic and finite interpolation targets.  Integral restriction
is tested by allowing a rational coboundary after clearing denominators.
The targets use the absolute Galois action, including for the two quintics.
-/

@[expose] public section

namespace TruthMines.Results.PureTwistControl

open scoped Padic
open QuinticRegulatorDescent IwasawaRegulatorIndex

noncomputable section

def disk (p b a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range a, (a - (b * j + padicValNat p (Nat.factorial j)))

def step (p b a : ℕ) : ℕ := disk p b (a + 1) - disk p b a

def deg (i : ℕ) : ℕ := if i = 0 then 1 else 2 * 3 ^ (i - 1)

def costAt (h j : ℕ) : ℕ :=
  ((deg h * h + deg h / 2) * j + deg h * padicValNat 3 (Nat.factorial j))

def faithfulLength (h t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, (t - costAt h j)

def regularLength (h a : ℕ) : ℕ := 3 ^ h * disk 3 (h + 1) a

def togetherLength (h a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1), deg i * disk 3 (h + 1) (a + i - h)

/-! ### Finite polynomial evaluation -/

abbrev Coeff (h a : ℕ) := Fin (3 ^ h * a) → ZMod (3 ^ a)

def regularEval {h a : ℕ} (v : Coeff h a) (y : ZMod (3 ^ a))
    (t : Fin (3 ^ h)) : ZMod (3 ^ a) :=
  ∑ j, if j.val % 3 ^ h = t.val then v j * (1 + 3 * y) ^ j.val else 0

/-- Coordinates of the j-th power of a primitive 3^i-th root,
after reduction by the cyclotomic polynomial. -/
def rootCoeff (i j : ℕ) (k : Fin (deg i)) : ℤ :=
  let r := j % 3 ^ i
  if r < deg i then (if r = k.val then 1 else 0)
  else if r - deg i = k.val ∨ r - deg i / 2 = k.val then -1 else 0

def charEval {h a : ℕ} (v : Coeff h a) (i : ℕ) (y : ZMod (3 ^ a))
    (k : Fin (deg i)) : ZMod (3 ^ a) :=
  ∑ j, v j * (1 + 3 * y) ^ j.val * (rootCoeff i j.val k : ZMod (3 ^ a))

def everyEval {h a : ℕ} (v : Coeff h a) (i : Fin (h + 1)) :=
  charEval v i.val

def Claim.regularCount : Prop :=
  ∀ h a : ℕ, 0 < a →
    Nat.card (Set.range (@regularEval h a)) = 3 ^ regularLength h a

def Claim.allCharacterCount : Prop :=
  ∀ h a : ℕ, 0 < a →
    Nat.card (Set.range (@everyEval h a)) = 3 ^ togetherLength h a

def Claim.faithfulCount : Prop :=
  ∀ h a : ℕ, 0 < h → 0 < a →
    Nat.card (Set.range fun v : Coeff h a => charEval v h) =
      3 ^ faithfulLength h (deg h * a)

/-- Joint character kernel and its image in the regular lattice at
one weight.  Here s may be smaller than the tested precision a. -/
abbrev Pass (h a : ℕ) := {v : Coeff h a // ∀ i y k, everyEval v i y k = 0}

def tag {h a : ℕ} (y : ZMod (3 ^ a)) (s : ℕ) (v : Pass h a) (k : Fin (3 ^ h)) :
    ZMod (3 ^ s) := ((regularEval v.val y k).val : ZMod (3 ^ s))

def Claim.conductor : Prop :=
  ∀ h a s : ℕ, 0 < a → s ≤ a → ∀ y : ZMod (3 ^ a),
    Nat.card (Set.range (@tag h a y s)) =
      3 ^ (∑ i ∈ Finset.range (h + 1), deg i * (s - (a + i - h)))

/-! ### Regular and primitive cyclotomic lattices -/

/-- When primitive is true, take the relative augmentation kernel
at positive conductor. At conductor zero both choices agree. -/
def Lattice (primitive : Bool) (h : ℕ) (v : Cells h) : Prop :=
  if primitive = true ∧ 0 < h then Relative h v else ∀ k, TraceZero (v k)

def IsClass (r : Roots) (n h : ℕ) (primitive : Bool) (c : G → Cells h) : Prop :=
  Continuous c ∧ (∀ g, Lattice primitive h (c g)) ∧
    ∀ g k, c (g * k) = c g + twisted r n h g (c k)

def Divisible (r : Roots) (n h : ℕ) (primitive : Bool) (E : Base) (s : ℕ)
    (c : G → Cells h) : Prop :=
  ∃ (k : ℕ) (t : Cells h), Lattice primitive h t ∧
    ∀ g : G, g ∈ E.fixingSubgroup → ∃ w : Cells h, Lattice primitive h w ∧
      (3 : ℤ_[3]) ^ k • c g - (twisted r n h g t - t) =
        (3 : ℤ_[3]) ^ (k + s) • w

def AllTwists (r : Roots) (h a : ℕ) (primitive : Bool) (E : Base) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c, IsClass r n h primitive c → Divisible r n h primitive E a c

def AllChars (r : Roots) (h a : ℕ) (E : Base) : Prop :=
  ∀ i : ℕ, i ≤ h → AllTwists r i a true E

def Test (r : Roots) (b : Bool) : Prop :=
  if b then SecondRoots r else Enumerates r

def correction (b : Bool) (j : ℕ) : ℕ := if b then 4 * (j - 1) else 0

def regPower (b : Bool) (h a : ℕ) : ℕ :=
  16 * regularLength h a + correction b (step 3 (h + 1) a)

def charPower (b : Bool) (h a : ℕ) : ℕ :=
  16 * togetherLength h a + correction b (∑ i ∈ Finset.range (h + 1),
    if h ≤ a + i then step 3 (h + 1) (a + i - h) else 0)

def singlePower (b : Bool) (h a : ℕ) : ℕ :=
  let t := deg h * a
  16 * faithfulLength h t +
    correction b (faithfulLength h (t + 1) - faithfulLength h t)

def Minimum (condition : Base → Prop) (exponent : ℕ) : Prop :=
  (∀ E : Base, Module.Finite ℚ E → condition E → 3 ^ exponent ∣ Module.finrank ℚ E) ∧
    ∃ E : Base, Module.Finite ℚ E ∧ condition E ∧ Module.finrank ℚ E = 3 ^ exponent

def Claim.regularDegree : Prop :=
  ∀ (r : Roots) (b : Bool), Test r b → ∀ h a : ℕ, 0 < a →
    Minimum (AllTwists r h a false) (regPower b h a)

def Claim.faithfulDegree : Prop :=
  ∀ (r : Roots) (b : Bool), Test r b → ∀ h a : ℕ, 0 < h → 0 < a →
    Minimum (AllTwists r h a true) (singlePower b h a)

def Claim.jointDegree : Prop :=
  ∀ (r : Roots) (b : Bool), Test r b → ∀ h a : ℕ, 0 < a →
    Minimum (AllChars r h a) (charPower b h a)

abbrev Source (r : Roots) (n h : ℕ) (primitive : Bool) :=
  {c : G → Cells h // IsClass r n h primitive c}

def coset {r : Roots} {n h : ℕ} {primitive : Bool} (E : Base) (s : ℕ)
    (c : Source r n h primitive) : Set (Source r n h primitive) :=
  {b | Divisible r n h primitive E s (fun g => c.val g - b.val g)}

def sizeAt (r : Roots) (n h : ℕ) (primitive : Bool) (E : Base) (s : ℕ) : ℕ :=
  Nat.card (Set.range (@coset r n h primitive E s))

def regExponent (b : Bool) (n h a s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1),
    let d := a + i - h
    let extra := if b = true ∧ n % 2 = 1 ∧ i < h ∧ h ≤ a + i then 1 else 0
    (2 * deg i - 1) * (s - d) + (s - (d + extra))

/-- Every Smith exponent at a minimum all-character field. The sizes
as s varies encode the entire profile, including primitive directions. -/
def Claim.integralGap : Prop :=
  ∀ (r : Roots) (b : Bool), Test r b → ∀ h a : ℕ, 0 < a →
    ∀ E : Base, Module.Finite ℚ E → AllChars r h a E →
      Module.finrank ℚ E = 3 ^ charPower b h a →
    ∀ n s : ℕ, 2 ≤ n →
      sizeAt r n h false E s = 3 ^ regExponent b n h a s ∧
        ∀ i : ℕ, i ≤ h → sizeAt r n i true E s = 3 ^ (2 * deg i * (s - a))

/-! ### Arbitrary lattices and algebraic extensions -/

namespace General

abbrev Group (K : Base) := K.fixingSubgroup
abbrev L (p d : ℕ) [Fact p.Prime] := Fin d → ℤ_[p]
abbrev Rep (K : Base) (p d : ℕ) [Fact p.Prime] :=
  Group K →* (L p d ≃ₗ[ℤ_[p]] L p d)

variable {K : Base} {p d : ℕ} [Fact p.Prime]

def cyc (p : ℕ) [Fact p.Prime] (g : Group K) : ℤ_[p] :=
  (cyclotomicCharacter A p g.val.toRingEquiv).val

def Good (ρ : Rep K p d) (S : ℕ) : Prop :=
  0 < S ∧ p ∣ S ∧ (∀ v, Continuous fun g => ρ g v) ∧
    ∀ (P : Ideal O), P.IsPrime → (S : O) ∉ P → ∀ g : Group K,
      Inertia P g.val → ρ g = 1

def tw (ρ : Rep K p d) (n : ℕ) (g : Group K) (v : L p d) : L p d :=
  cyc p g ^ n • ρ g v

def One (ρ : Rep K p d) (S n : ℕ) (c : Group K → L p d) : Prop :=
  Continuous c ∧ (∀ g h, c (g * h) = c g + tw ρ n g (c h)) ∧
    ∀ (P : Ideal O), P.IsPrime → (S : O) ∉ P → ∀ g : Group K,
      Inertia P g.val → c g = 0

def CanDivide (ρ : Rep K p d) (n : ℕ) (E : Base) (a : ℕ)
    (c : Group K → L p d) : Prop :=
  ∃ (k : ℕ) (t : L p d), ∀ g : Group K, g.val ∈ E.fixingSubgroup →
    ∃ w : L p d, (p : ℤ_[p]) ^ k • c g - (tw ρ n g t - t) =
      (p : ℤ_[p]) ^ (k + a) • w

def Simultaneous (ρ : Rep K p d) (S n₀ a : ℕ) (E : Base) : Prop :=
  K ≤ E ∧ Module.Finite ℚ E ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ c, One ρ S n c → CanDivide ρ n E a c

/-- Universal quadratic growth, with a lower bound even on the p-part
of every admissible degree.  Choosing a deeper generator is allowed. -/
def Claim.quadratic : Prop :=
  ∀ (K : Base) (p d : ℕ) [Fact p.Prime] (ρ : Rep K p d) (S n₀ b : ℕ),
    Module.Finite ℚ K → 2 < p → 0 < d → Good ρ S → 0 < b →
    (∃ g : Group K, cyc p g = 1 + (p : ℤ_[p]) ^ b) →
      ∃ C : ℕ, ∀ a : ℕ, 0 < a →
        (∀ E : Base, Simultaneous ρ S n₀ a E →
          disk p b a + padicValNat p (Module.finrank ℚ K) ≤
            padicValNat p (Module.finrank ℚ E) + C * a) ∧
        ∃ E : Base, Simultaneous ρ S n₀ a E ∧
          Module.finrank ℚ E ≤ Module.finrank ℚ K * p ^ (C * a ^ 2)

abbrev Global (ρ : Rep K p d) (S n : ℕ) :=
  {c : Group K → L p d // One ρ S n c}

def fiber (ρ : Rep K p d) (S n : ℕ) (E : Base) (a : ℕ)
    (c : Global ρ S n) : Set (Global ρ S n) :=
  {b | CanDivide ρ n E a (fun g => c.val g - b.val g)}

def amount (ρ : Rep K p d) (S n : ℕ) (E : Base) (a : ℕ) : ℕ :=
  Nat.card (Set.range (fiber ρ S n E a))

/-- On a punctured arithmetic neighborhood of every integer weight,
the finite Smith exponents are affine in the valuation of the step.
E may be infinite, so the number of finite exponents can be zero. -/
def Claim.profile : Prop :=
  ∀ (K : Base) (p d : ℕ) [Fact p.Prime] (ρ : Rep K p d) (S : ℕ),
    Module.Finite ℚ K → 2 < p → Good ρ S →
    ∀ E : Base, K ≤ E → ∀ n : ℕ,
      ∃ c r : ℕ, ∃ intercept slope : Fin r → ℕ,
        ∀ m a : ℕ, 0 < m →
          amount ρ S (n + (p - 1) * p ^ c * m) E a =
            p ^ (∑ i, (a - (intercept i + slope i * padicValNat p m)))

/-- The absolute simplicity test uses the linear span over Q_p
with scalar denominators cleared, either globally or on ker chi. -/
def Full (ρ : Rep K p d) (kerOnly : Bool) : Prop :=
  ∀ A : L p d →ₗ[ℤ_[p]] L p d, ∃ (b m : ℕ) (g : Fin m → Group K) (w : Fin m → ℤ_[p]),
    (∀ i, kerOnly = true → cyc p (g i) = 1) ∧
      ∀ v, (p : ℤ_[p]) ^ b • A v = ∑ i, w i • ρ (g i) v

def Generic (ρ : Rep K p d) (S : ℕ) (r : Fin (p - 1) → ℕ) : Prop :=
  ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ i : Fin (p - 1), n % (p - 1) = i.val →
    amount ρ S n K 1 = p ^ r i

/-- Exact leading profile up to an additive linear error for a full
cyclotomic base and absolutely simple restriction to ker chi. -/
def Claim.leading : Prop :=
  ∀ (K : Base) (p d : ℕ) [Fact p.Prime] (ρ : Rep K p d) (S n₀ : ℕ),
    Module.Finite ℚ K → 2 < p → 0 < d → Good ρ S → Full ρ true →
    (∀ u : ℤ_[p]ˣ, ∃ g : Group K, cyc p g = u.val) →
    ∃ (r : Fin (p - 1) → ℕ) (C : ℕ), Generic ρ S r ∧
      ∀ a : ℕ, 0 < a →
        let cost := d * (∑ i, r i) * disk p 1 a
        (∀ E : Base, Simultaneous ρ S n₀ a E →
          cost + padicValNat p (Module.finrank ℚ K) ≤
            padicValNat p (Module.finrank ℚ E) + C * a) ∧
        ∃ E : Base, Simultaneous ρ S n₀ a E ∧
          Module.finrank ℚ E ≤ Module.finrank ℚ K * p ^ (cost + C * a)

/-! ### The joint Taylor image underlying the dimension bound -/

def LinearKernel (ρ : Rep K p d) (g : Group K) : Prop :=
  ρ g = 1 ∧ cyc p g = 1

/-- A scalar Taylor action factoring through the cyclotomic character.
The first derivative is nonzero somewhere. -/
def ScalarFamily (z : Group K → ℕ → ℤ_[p]) : Prop :=
  (∀ i, Continuous fun g => z g i) ∧ (∀ g, z g 0 = 1) ∧
    (∀ g h, cyc p g = cyc p h → z g = z h) ∧
    (∃ g, z g 1 ≠ 0) ∧
    ∀ g h i, z (g * h) i = ∑ j ∈ Finset.range (i + 1), z g j * z h (i - j)

def Jet (ρ : Rep K p d) (z : Group K → ℕ → ℤ_[p]) (n s : ℕ)
    (c : Group K → ℕ → L p d) : Prop :=
  (∀ i, i < s → Continuous fun g => c g i) ∧
    ∀ g h i, i < s → c (g * h) i = c g i +
      ∑ j ∈ Finset.range (i + 1), z g j • tw ρ n g (c h (i - j))

def Indep {m : ℕ} (ρ : Rep K p d) (n : Fin m → ℕ)
    (c : Fin m → Group K → ℕ → L p d) : Prop :=
  ∀ (t : ℕ) (a : Fin m → ℤ_[p]) (w : L p d),
    (∀ g, (∑ i, if n i = t then a i • c i g 0 else 0) = tw ρ t g w - w) →
      ∀ i, n i = t → a i = 0

def NormalOver (K E : Base) : Prop :=
  K ≤ E ∧ ∀ g h : Group K, h.val ∈ E.fixingSubgroup →
    (g * h * g⁻¹).val ∈ E.fixingSubgroup

/-- Joint full lattice in the translation group. Normality upgrades
vanishing on the intersection of the two kernels to vanishing on the
entire absolute group of E, even at higher Taylor orders. -/
def Claim.jetImage : Prop :=
  ∀ (K : Base) (p d : ℕ) [Fact p.Prime] (ρ : Rep K p d),
    Module.Finite ℚ K → 2 < p → 1 < d → (∀ v, Continuous fun g => ρ g v) →
    Full ρ false → ∀ (z : Group K → ℕ → ℤ_[p]), ScalarFamily z →
    ∀ (m : ℕ) (n s : Fin m → ℕ) (c : Fin m → Group K → ℕ → L p d),
    (∀ i, 0 < s i ∧ Jet ρ z (n i) (s i) (c i)) → Indep ρ n c →
    (∃ b : ℕ, ∀ v : Fin m → ℕ → L p d, ∃ g : Group K,
      LinearKernel ρ g ∧ ∀ i j, j < s i → c i g j = (p : ℤ_[p]) ^ b • v i j) ∧
    ∀ E : Base, NormalOver K E →
      (∀ g : Group K, LinearKernel ρ g → g.val ∈ E.fixingSubgroup →
        ∀ i j, j < s i → c i g j = 0) →
      ∀ g : Group K, g.val ∈ E.fixingSubgroup →
        ∀ i j, j < s i → c i g j = 0

end General

end

end TruthMines.Results.PureTwistControl
