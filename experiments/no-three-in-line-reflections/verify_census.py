"""Verify every maximizer for the odd orders 35 through 59."""

from radii import verify

# (maximum, number of maximizers)
CLAIMS = {
    35: (64, 17), 37: (68, 5), 39: (72, 17),
    41: (76, 3), 43: (80, 12), 45: (84, 3), 47: (92, 1),
    49: (92, 4), 51: (96, 6), 53: (100, 1), 55: (104, 2),
    57: (108, 1), 59: (112, 5),
}

# Flammenkamp's table_min_defect, full column.
CONTROLS = {5: (8, 2), 9: (16, 3), 17: (32, 3), 19: (32, 50), 25: (48, 1), 33: (64, 1)}

if __name__ == "__main__":
    verify(CLAIMS, CONTROLS)
