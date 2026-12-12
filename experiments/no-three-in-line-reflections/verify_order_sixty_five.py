"""Verify the defect-ten bound at 65 without counting their maximizers."""

from radii import verify

CLAIMS = {65: (120, None)}

# Exercise both a perfect cover and covers with one omitted radius.
CONTROLS = {5: (8, 2), 19: (32, 50)}

if __name__ == "__main__":
    verify(CLAIMS, CONTROLS)
