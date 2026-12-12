"""Verify the defect-ten bounds at 61 and 63 without counting their maximizers."""

from radii import verify

CLAIMS = {61: (112, None), 63: (116, None)}

# Exercise both a perfect cover and covers with one omitted radius.
CONTROLS = {5: (8, 2), 19: (32, 50)}

if __name__ == "__main__":
    verify(CLAIMS, CONTROLS)
