"""Generate structurally valid but mathematically incorrect witnesses."""

from pathlib import Path
import sys


def main():
    directory = Path(__file__).parent
    target = Path(sys.argv[1])
    score = (directory / "score.txt").read_text().splitlines()
    # Increasing k increases the right hand side of the first estimate
    # at q = b = 173/240, where tau is positive.
    index = 1 + 61 + 173
    k, c, t = map(int, score[index].split())
    score[index] = f"{k + 10**10} {c} {t}"
    (target / "bad-score.txt").write_text("\n".join(score) + "\n")

    # The first cube contains s = (0,0,0). A constant weight 0.09 on
    # a group at q = 1 makes even the zero-size corner fail.
    weights = (directory / "weights.txt").read_text().splitlines()
    weights[0] = " ".join(map(str, [9 * 10**9] + [0] * 20 + [9 * 10**9]))
    (target / "bad-weights.txt").write_text("\n".join(weights) + "\n")


if __name__ == "__main__":
    main()
