"""Finite hypotheses for the optima with seven ternary coordinates."""

from sections import verify


if __name__ == "__main__":
    verify(5, 7, 8, 9, 0, None, 533, 0, {})
    verify(5, 7, 8, 8, 7, "eight-rows-distance-eight.txt",
           707, 31636, {3: 1, 4: 517, 5: 2217, 6: 94})
