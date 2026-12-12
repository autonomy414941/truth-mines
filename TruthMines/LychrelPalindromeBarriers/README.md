# The 196 Problem & Lychrel Palindrome Barriers

Pure-kernel Lean 4 formalization (`zero sorry`, `zero native_decide`, standard axioms only) of the
**196 Problem** and **Lychrel Numbers** (reverse-and-add iteration `n ↦ n + rev_b(n)`).

## Main Results & Module Overview

- `Defs.lean`: Base-`b` reverse-and-add operator (`fromDigitsLSB`, `digitReverse`, `reverseAdd`),
  palindromicity (`IsPalindrome`), Lychrel orbits (`lychrelOrbit`), and the Lychrel predicate
  (`IsLychrel`).
- `BinaryAndPowerOfTwoLychrel.lean`: Unconditional proof of the Sprague–Sutcliffe theorem in base
  `2` via an exact 4-step periodic digit-block state machine (`sprague_orbit_nonpal`,
  `isLychrel_spragueNum` for all `k ≥ 2`, and `isLychrel_twenty_two : IsLychrel 2 22`).
- `ModuloBasePlusOneBarrier.lean`: Universal `(b + 1)`-modular invariants for arbitrary base `b`:
  - `even_palindrome_dvd_base_add_one`: every even-length base-`b` palindrome is divisible by
    `b + 1` (proved for all `b`, including even `b + 1`),
  - `reverseAdd_even_len_dvd`: every even-length integer maps to a multiple of `b + 1`,
  - `reverseAdd_odd_len_dvd_iff`: for odd `b + 1` (e.g. `b = 10`), odd-length steps preserve
    divisibility by `b + 1`,
  - `two_digit_no_carry_palindrome`: carry-free 2-digit numbers terminate in one step.
- `TrajectoryData.lean`, `TrajectoryAndWorldRecord.lean`: Carry-propagating LSB-first base-10
  digit-list engine (`stepDigitsTen`, proved equal to `Nat.digits 10 (reverseAdd 10 n)` in
  `orbitDigitsTen_eq`) and step-by-step witness chains (`traceEightyNine`,
  `traceTenNineEleven`, `traceWorldRecord`, `traceOneNinetySix`) giving pure-kernel (`by rfl`)
  certifications of:
  - `89` reaching `8813200023188` in `24` steps (`eighty_nine_hits_pal_at_twenty_four`),
  - `10911` reaching a `28`-digit palindrome in `55` steps (`ten_nine_eleven_delayed_fifty_five`),
  - World-record delayed palindrome `1,186,060,307,891,929,990` reaching a `119`-digit
    palindrome at step `261` (`world_record_delayed_palindrome_two_sixty_one`),
  - `196` remaining non-palindromic through its first `100` steps
    (`one_ninety_six_nonpal_hundred_steps`).
- `Questions.lean`: `#frontier` registration of `IsLychrel 10 196`, `∃ n, IsLychrel 10 n`, and
  all settled theorems.

## References

- R. Sprague, *Über das Rechnen mit umgekehrten Ziffern*, Math. Ann. / Praxis (1948) (base-2
  Lychrel family `10110_2 = 22`).
- A. Sutcliffe, *Integers that are multiplied when their digits are reversed*, Math. Mag. **39**
  (1966), 282–287.
- W. VanLandingham, *196 and Other Lychrel Numbers* (world-record 261-step delayed palindrome
  `1186060307891929990`, 2005).
- Formal Conjectures Catalog: `LychrelNumbers.isLychrel10_196`,
  `LychrelNumbers.no_lychrel_numbers_base10`.
