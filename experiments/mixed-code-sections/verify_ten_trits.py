"""Finite hypotheses for the optima with ten ternary coordinates."""

from sections import verify


if __name__ == "__main__":
    verify(3, 10, 9, 10, 8, "ten-rows-distance-nine.txt",
           10, 66240, {4: 178, 5: 399, 6: 57, 7: 3})
