# Pseudo-Solution Rank-Defect, All-Prime Quadratic Polar Equidistribution, and Hardness-Magnification Locality Verifier

Exact zero-float integer and $\mathbb{F}_p$ executable verification accompanying:
- `TruthMines/PvsNPBarriers/PseudoSolutionRankDefect.lean`
- `TruthMines/PvsNPBarriers/QuadraticBilinearDispersion.lean`
- `TruthMines/PvsNPBarriers/MagnificationLocalityBarrier.lean`
- `TruthMines/PvsNPBarriers/PseudoSolutionQuestions.lean`

## Commands

```bash
python3 -B -m unittest discover -s experiments/pseudo-solution-and-magnification-barriers -v
python3 -B -O -m unittest discover -s experiments/pseudo-solution-and-magnification-barriers -v
python3 -B tools/check_records.py experiments/pseudo-solution-and-magnification-barriers TruthMines/PvsNPBarriers/PseudoSolutionQuestions.lean
```
