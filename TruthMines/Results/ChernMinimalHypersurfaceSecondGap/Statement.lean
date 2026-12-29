module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Statement.Models

/-!
# Statements for Chern's Second Gap Conjecture Pinching Records

Declares the 28 settled second-pinching claims over both the principal-frame 4-jet models
(`CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`) and the
general-orthonormal-frame 5-jet models (`GaussCodazziCompleteModel`, `GaussCodazziCompactModel`).
All proofs live in `TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Solution`.
Open conjectures are preserved verbatim in `TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Questions`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ChernMinimalHypersurfaceSecondGap

/-- **All-Dimensions Harmonic Second Pinching Bound (`S > (18 / 11) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(18 / 11) n < S`. -/
def Claim.chernSecondGapGt18Div11AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (18 / 11 : ℝ) * (n : ℝ) < S

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (18 / 11) n`, `n ≥ 4`)**. -/
def Claim.chernGaussCodazziSecondGapGt18Div11AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (18 / 11 : ℝ) * (n : ℝ) < S

/-- **Medium-Dimension Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
def Claim.chernSecondGapGt5Div3Le20_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 20 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
def Claim.chernGaussCodazziSecondGapGt5Div3Le20_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 20 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

/-- **Dimensions `4 ≤ n ≤ 10` Second Pinching Bound (`S > (17 / 10) n`)**. -/
def Claim.chernSecondGapGt17Div10Le10_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 10 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

/-- **General-Frame `4 ≤ n ≤ 10` Pinching Bound (`S > (17 / 10) n`)**. -/
def Claim.chernGaussCodazziSecondGapGt17Div10Le10_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 10 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

/-- **Dimensions `4 ≤ n ≤ 8` Second Pinching Bound (`S > (12 / 7) n`)**. -/
def Claim.chernSecondGapGt12Div7Le8_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (12 / 7 : ℝ) * (n : ℝ) < S

/-- **General-Frame `4 ≤ n ≤ 8` Pinching Bound (`S > (12 / 7) n`)**. -/
def Claim.chernGaussCodazziSecondGapGt12Div7Le8_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (12 / 7 : ℝ) * (n : ℝ) < S

/-- **Dimensions `4 ≤ n ≤ 7` Second Pinching Bound (`S > (40 / 23) n`)**. -/
def Claim.chernSecondGapGt40Div23Le7_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (40 / 23 : ℝ) * (n : ℝ) < S

/-- **General-Frame `4 ≤ n ≤ 7` Pinching Bound (`S > (40 / 23) n`)**. -/
def Claim.chernGaussCodazziSecondGapGt40Div23Le7_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (40 / 23 : ℝ) * (n : ℝ) < S

/-- **Dimensions `4 ≤ n ≤ 6` Second Pinching Bound (`S > (7 / 4) n`)**. -/
def Claim.chernSecondGapGt7Div4Le6_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 6 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (7 / 4 : ℝ) * (n : ℝ) < S

/-- **General-Frame `4 ≤ n ≤ 6` Pinching Bound (`S > (7 / 4) n`)**. -/
def Claim.chernGaussCodazziSecondGapGt7Div4Le6_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 6 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (7 / 4 : ℝ) * (n : ℝ) < S

/-- **Dimensions `4 ≤ n ≤ 5` Second Pinching Bound (`S > (25 / 14) n`)**. -/
def Claim.chernSecondGapGt25Div14Le5_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 5 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (25 / 14 : ℝ) * (n : ℝ) < S

/-- **General-Frame `4 ≤ n ≤ 5` Pinching Bound (`S > (25 / 14) n`)**. -/
def Claim.chernGaussCodazziSecondGapGt25Div14Le5_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 5 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (25 / 14 : ℝ) * (n : ℝ) < S

/-- **Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**:
surpasses `S > 7` and Cheng–Li–Wei (`arXiv:2610.05276v1`, `S > (50000 / 29609) n`). -/
def Claim.chernSecondGapGt50Div27Dim4_proved : Prop :=
∀ (S : ℝ), TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel 4 S →
    ((4 : ℕ) : ℝ) < S → (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S

/-- **General-Frame Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**. -/
def Claim.chernGaussCodazziSecondGapGt50Div27Dim4_proved : Prop :=
∀ (S : ℝ), TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel 4 S →
    ((4 : ℕ) : ℝ) < S → (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S

/-- **All-Dimensions Improved Second Pinching Bound (`S > (13 / 8) n` for all `n ≥ 4`)**. -/
def Claim.chernSecondGapGt13Div8AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (13 / 8 : ℝ) * (n : ℝ) < S

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (13 / 8) n`, `n ≥ 4`)**. -/
def Claim.chernGaussCodazziSecondGapGt13Div8AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (13 / 8 : ℝ) * (n : ℝ) < S

/-- **Medium-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
def Claim.chernSecondGapGt5Div3Le14_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 14 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
def Claim.chernGaussCodazziSecondGapGt5Div3Le14_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 14 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

/-- **Low-Dimension Improved Second Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
def Claim.chernSecondGapGt17Div10Le7_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

/-- **General-Frame Low-Dimension Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
def Claim.chernGaussCodazziSecondGapGt17Div10Le7_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

/-- **Four-Dimensional Improved Second Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
def Claim.chernSecondGapGt7Div4Dim4_proved : Prop :=
∀ (S : ℝ), TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel 4 S →
    ((4 : ℕ) : ℝ) < S → (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S

/-- **General-Frame Four-Dimensional Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
def Claim.chernGaussCodazziSecondGapGt7Div4Dim4_proved : Prop :=
∀ (S : ℝ), TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziCompleteModel 4 S →
    ((4 : ℕ) : ℝ) < S → (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S

/-- **All-Dimensions Improved Second Pinching Bound (`S > (21 / 13) n` for all `n ≥ 4`)**. -/
def Claim.chernSecondGapGt21Div13AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (21 / 13) n`, `n ≥ 4`)**. -/
def Claim.chernCompactSecondGapGt21Div13AllDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → TruthMines.ChernMinimalHypersurfaceSecondGap.CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

/-- **Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
def Claim.chernSecondGapGt5Div3LowDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

/-- **Closed Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
def Claim.chernCompactSecondGapGt5Div3LowDim_proved : Prop :=
∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → TruthMines.ChernMinimalHypersurfaceSecondGap.CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

end TruthMines.Results.ChernMinimalHypersurfaceSecondGap
